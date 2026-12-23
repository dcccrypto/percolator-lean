/- Compiled insurance-handler contracts and their refinement into insurance pool traces. -/
import Percolator.Layout
import LeanSVM.Verify
import LeanSVM.Verify.LinkedCpiAuto
import LeanSVM.Verify.SharePoolAuto
import Percolator.InsuranceModule

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.CpiInvokeAuto (signedCall_of_checked resolveMeta)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_hdr stackOnly_preserves_readPubkey
  stackOnly_preserves_readU64 stackOnly_of_memEqOutside)

namespace Percolator.Verify.TypedInsuranceSpecs

/-- Optional minimum decoding is a pure read and preserves the entry state. -/
theorem withdrawMinRead {β : Type} {c : Bool} {ptr : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s t : SvmState}
    (h : (if c = true then loadU64 ptr 9 >>= f else pure 0 >>= f) s = .ok r t) :
    f (if c = true then s.readU64 (ptr + 9) else 0) s = .ok r t := by
  cases c
  · simpa only [Bool.false_eq_true, ↓reduceIte, pure_bind] using h
  · simp only [↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU64_ok h

/-! ### Handler execution lemmas -/
theorem runOfPoolKind {input : Ptr} {k : UInt8} {g : UInt8 → Ptr → SolanaM Unit} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : (peekPoolKind input >>= fun k' => g k' input) s = .ok () s') :
    g k input s = .ok () s' :=
  let ⟨_, _, p, tail⟩ := (do_bind_ok_iff ..).mp h
  let ⟨hk, hs⟩ := SvmStep.ok.inj (hK.symm.trans p)
  hk ▸ hs ▸ tail
def inAccMem (p : Ptr) (len : Nat) : Prop := WireAuto.CpiBufAuto.inAccMem p len
private theorem stack_frame_readU64 {s t : SvmState} {p : Ptr} (hm : inAccMem p 8)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : t.readU64 p = s.readU64 p :=
  stackOnly_preserves_readU64 (stackOnly_of_memEqOutside h) hm
private theorem stackWord {s t : SvmState} {p size off : Ptr} (valid : SpanValid p size)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) (fit : off.toNat + 8 ≤ size.toNat) :
    t.readU64 (p + off) = s.readU64 (p + off) := stack_frame_readU64 (inAccMem_sub valid fit) h
private theorem stack_frame_readU32 {s t : SvmState} {p : Ptr} (hm : inAccMem p 4)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : t.readU32 p = s.readU32 p :=
  DispatchFrameTactic.memEqOutside_readU32 h (Nat.le_of_lt hm.2) fun _ hx => Nat.not_lt.mpr (Nat.le_trans hm.1 hx.1)
private theorem stack_frame_readPubkey {s t : SvmState} {p : Ptr} (hm : inAccMem p 32)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : readPubkey t p = readPubkey s p :=
  stackOnly_preserves_readPubkey (stackOnly_of_memEqOutside h) hm
private theorem ins_getClockSlot_eq (r : UInt64) (s s' : SvmState)
    (h : InsuranceModule.getClockSlot s = .ok r s') : LeanSVM.getClockSlot s = .ok r s' := by
  unfold InsuranceModule.getClockSlot at h
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using h
theorem pubkeyCopy_meta {dst src : Ptr} {s s' : SvmState} (h : pubkeyCopy dst src s = .ok () s') :
    s'.cpiHandler = s.cpiHandler ∧ s'.slot = s.slot := by
  cases h
  exact ⟨rfl, rfl⟩
theorem writeU64_cpi {s : SvmState} {p v : UInt64} : (s.writeU64 p v).cpiHandler = s.cpiHandler := rfl
theorem writeU32_cpi {s : SvmState} {p : UInt64} {v : UInt32} :
    (s.writeU32 p v).cpiHandler = s.cpiHandler := rfl
/-- The CPI handler and linked-callee registry survive a scratch-only computation. -/
def CfgEq (s u : SvmState) : Prop :=
  u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs
private theorem CfgEq.refl (s : SvmState) : CfgEq s s := ⟨rfl, rfl⟩
private theorem CfgEq.trans {s u t : SvmState} (h : CfgEq u t) (g : CfgEq s u) : CfgEq s t :=
  ⟨h.1.trans g.1, h.2.trans g.2⟩
private theorem cfgEq_of_swap {α : Type} {m : SolanaM α} (hm : LinkedCpiAuto.SwapCpiFree m)
    {s a s'} (h : m s = .ok a s') : CfgEq s s' := hm.preserves_cfg h
/-- Scratch writes, loads and arithmetic never touch the registered linked-callee list. -/
private def LinkPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → s'.linkedCalleeProgs = s.linkedCalleeProgs
theorem LinkPres.mulDiv (a b d : UInt64) : LinkPres (LeanSVM.Math.mulDiv64 a b d) :=
  fun _ _ _ h => (LinkedCpiAuto.SwapCpiFree.mulDiv64 a b d).preserves_cfg h |>.2
theorem LinkPres.zeroWords (base off nWords : UInt64) : LinkPres (CPI.zeroWords base off nWords) :=
  fun _ _ _ h => (LinkedCpiAuto.SwapCpiFree.zeroWords base off nWords).preserves_cfg h |>.2
theorem pubkeyCopy_link {dst src : Ptr} {s s' : SvmState} (h : pubkeyCopy dst src s = .ok () s') :
    s'.linkedCalleeProgs = s.linkedCalleeProgs := by
  cases h
  rfl
theorem writeU64_link {s : SvmState} {p v : UInt64} :
    (s.writeU64 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl
theorem writeU32_link {s : SvmState} {p : UInt64} {v : UInt32} :
    (s.writeU32 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl
theorem readsOfMemEq {s t : SvmState} (h : t.mem = s.mem) (p : Ptr) :
    t.readU64 p = s.readU64 p ∧ t.readU8 p = s.readU8 p := by
  simp only [SvmState.readU64, SvmState.readU32, SvmState.readU8, h, and_self]
theorem requireMarketId_ok {p m : Ptr} {s t : SvmState} (h : requireMarketId p m s = .ok () t) :
    t = s ∧ s.readU64 (p + InsPoolOff.marketId) = s.readU64 (m + MktOff.marketId) := by
  simp only [requireMarketId, do_bind_ok_iff, loadU64_ok_iff, require_ok_iff, beq_iff_eq] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, hEq, rfl⟩ := h
  exact ⟨rfl, hEq⟩
theorem poolCashOff_zero : poolCashOff 0 = MktOff.insurance := rfl
theorem poolWithdrawOp_zero : poolWithdrawOp 0 = IxOp.withdrawInsurance := rfl
theorem poolTag_zero : poolTag 0 = TAG_INS_POOL := rfl
theorem poolCashOff_one : poolCashOff 1 = MktOff.buffer := rfl
theorem poolWithdrawOp_one : poolWithdrawOp 1 = IxOp.withdrawBuffer := rfl
theorem poolTag_one : poolTag 1 = TAG_BUF_POOL := rfl
theorem poolCashOff_cases (k : UInt8) : poolCashOff k = MktOff.insurance ∨ poolCashOff k = MktOff.buffer := by
  by_cases h : k = 0
  all_goals simp [poolCashOff, h]
theorem poolCashOff_fit (k : UInt8) : (poolCashOff k).toNat + 8 ≤ MktOff.size.toNat := by
  rcases poolCashOff_cases k with h | h
  all_goals
    rw [h]
    decide
private theorem nonzeroSeedPointer {p : UInt64} (h : 0 < p.toNat) : (p == 0) = false :=
  beq_eq_false_iff_ne.mpr fun e => by simp [e] at h
private theorem oneSeedByte (m : UInt64 → UInt8) (a : UInt64) : memReadBytes m a 1 = [m a] := rfl
private theorem readOtherSeedWord {st : SvmState} {b k j v : UInt64} (hb : b.toNat + 176 ≤ 2 ^ 64)
    (hk : k.toNat + 8 ≤ 176) (hj : j.toNat + 8 ≤ 176) (hd : k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) :
    (st.writeU64 (b + k) v).readU64 (b + j) = st.readU64 (b + j) := by
  have ek : (b + k).toNat = b.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have ej : (b + j).toNat = b.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint
  rw [ek, ej, show (8 : UInt64).toNat = 8 from rfl]
  omega
private abbrev poolSignerBytes (tag : UInt64) (market : Pubkey) (cooldown delay : UInt64) (bump : UInt8) :=
  u64ToLeBytes tag ++ pubkeyToBytes market ++ u64ToLeBytes cooldown ++ (if delay = 0 then [] else u64ToLeBytes delay) ++
    [bump]
private theorem poolSeedGroup {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState} (hNe : sbuf ≠ 0)
    (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat) (hMk : inAccMem mk 32) (hCd : inAccMem cd 8)
    (hDl : sbuf.toNat + 176 ≤ dl.toNat ∧ dl.toNat + 8 < 2 ^ 64)
    (h : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s') :
    (∀ {lo hi s₀}, lo.toNat ≤ sbuf.toNat → sbuf.toNat + 176 ≤ hi.toNat → CpiInvokeAuto.CpiScratchFrame lo hi s₀ s →
      CpiInvokeAuto.CpiScratchFrame lo hi s₀ s') ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
      memEqOutside s'.mem s.mem (inSpanNat sbuf 176) ∧ ∀ {s₀ : SvmState},
      memEqOutside s.mem s₀.mem (fun x => x.toNat < STACK_MEM_HI.toNat) → decodeSignerSeedGroup s'.mem
      (s'.readU64 (sbuf + 80)) (s'.readU64 (sbuf + 80 + 8)).toNat = some (poolSignerBytes tag (readPubkey s₀ mk)
      (s₀.readU64 cd) (s.readU64 dl) bump) := by
  obtain ⟨⟨hMk1, hMk2⟩, ⟨hCd1, hCd2⟩, ⟨hDl1, hDl2⟩⟩ := And.intro hMk (And.intro hCd hDl)
  have hb : sbuf.toNat + 176 ≤ 2 ^ 64 := by omega
  have n8 : 0 < (sbuf + 8).toNat := by svm_frame_arith
  unfold writeInsPoolPdaSeedsD writeInsPoolPdaSeeds writeInsPoolPdaSeeds5 at h
  svm_symexec +split h
  all_goals
    simp only [u64_add_assoc, u64_add_0, UInt64.reduceAdd] at *
    have fr : memEqOutside s'.mem s.mem (inSpanNat sbuf 176) := by svm_frame_close
    have r0 : s'.readU64 sbuf = tag := by svm_frame_close
    have rb : s'.mem (sbuf + 8) = bump := (by svm_frame_close : s'.readU8 (sbuf + 8) = bump)
    have rk : readPubkey s' mk = readPubkey s mk := by svm_frame_close
    have rc : s'.readU64 cd = s.readU64 cd := by svm_frame_close
    have rd : s'.readU64 dl = s.readU64 dl := by svm_frame_close
    first
    | subst hs₁₄ hs₁₃ hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    | subst hs₁₂ hs₁₁ hs₁₀ hs₉ hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    refine ⟨fun l h sc => sc.step rfl rfl rfl rfl rfl rfl rfl fr fun x hx => by
      unfold inSpanNat at hx
      omega, rfl, rfl, rfl, fr, fun base => ?_⟩
    simp (disch := first | assumption | decide) only [readOtherSeedWord, SvmState.readU64_writeU64_same,
      decodeSignerSeedGroup, memReadU64_eq_readU64, u64_add_assoc, UInt64.reduceAdd, UInt64.reduceToNat,
      memReadBytes_8_eq_u64ToLeBytes, oneSeedByte, rb, memReadBytes_32_eq_pubkeyToBytes, r0, rd,
      rk.trans (stack_frame_readPubkey hMk base), rc.trans (stack_frame_readU64 hCd base),
      beq_eq_false_iff_ne.mpr hNe, nonzeroSeedPointer (p := mk) (by omega), nonzeroSeedPointer (p := cd) (by omega),
      nonzeroSeedPointer (p := dl) (by omega), nonzeroSeedPointer n8]
    simp [hc, MAX_PDA_SEED_LEN, poolSignerBytes]
private def DepositPricing (amount total nav minted newTotal : Nat) : Prop :=
  (total = 0 ∧ DEAD_INS_SHARES.toNat < amount ∧ minted = amount - DEAD_INS_SHARES.toNat ∧ newTotal = nav + amount ∧
    DEAD_INS_SHARES.toNat + minted ≤ newTotal) ∨
  (0 < total ∧ 0 < nav ∧ 0 < minted ∧ minted = (amount * total) / nav ∧ newTotal = total + minted)
private theorem deposit_cpi_trace {core : AccountView} {accs amount : UInt64} {op : UInt8} {s s' : SvmState}
    (h : cpiDepositInsurance core accs amount op s = .ok () s') :
    ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7 := by
  unfold cpiDepositInsurance at h
  iterate 25 obtain ⟨_, _, _, h⟩ := (do_bind_ok_iff ..).mp h
  rw [(signedCall_of_checked h).trace]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  exact ⟨_, rfl, rfl, rfl⟩
private theorem takeAllocation {β : Type} {n : UInt64} {f : Ptr → SolanaM β} {r : β} {s t : SvmState}
    (h : (stackAlloc n >>= f) s = .ok r t) : ∃ p u, f p u = .ok r t := let ⟨p, u, _, h⟩ := (bind_ok_iff ..).mp h
  ⟨p, u, h⟩
theorem peel_optLoad {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if len ≥ n then loadU64 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU64 (p + off) else 0) s = .ok r s' := by
  by_cases c : len ≥ n
  · simpa only [c, ↓reduceIte] using SvmPeel.bind_loadU64_ok (by simpa only [c, ↓reduceIte] using h)
  · simpa only [c, ↓reduceIte, pure_bind] using h
theorem peel_optLoadU8 {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if len ≥ n then loadU8 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU8 (p + off) else 0) s = .ok r s' := by
  by_cases c : len ≥ n
  · simpa only [c, ↓reduceIte] using SvmPeel.bind_loadU8_ok (by simpa only [c, ↓reduceIte] using h)
  · simpa only [c, ↓reduceIte, pure_bind] using h
theorem deposit_at_combined_nav_preserves_both (I F S amt : Nat) (hNav : 0 < I + F) (hS : 0 < S) :
    let minted := (amt * S) / (I + F)
    (I + F) * (S + minted) ≤ (I + F + amt) * S ∧ I * (S + minted) ≤ (I + amt) * S := by
  have _ := hNav
  have _ := hS
  exact (SharePoolAuto.deposit_floor_nonDilutive (Nat.le_add_right I F) rfl).symm
theorem withdraw_cash_only_preserves_both (I F S b : Nat) (hS : 0 < S) (hLe : b ≤ S) :
    let payout := (b * I) / S
    payout ≤ I ∧ I * (S - b) ≤ (I - payout) * S ∧ (I + F) * (S - b) ≤ (I - payout + F) * S ∧
      (0 < F → 0 < b → (I + F) * (S - b) < (I - payout + F) * S) := by
  have hCash : I * (S - b) ≤ (I - (b * I) / S) * S := SharePool.burn_nav_monotone b S I hLe hS
  have hFLe := Nat.mul_le_mul_left F (Nat.sub_le S b)
  simp only [Nat.add_mul]
  refine ⟨SharePool.redemptionOf_le_nav b S I hS hLe, hCash, by omega, fun hF _ => ?_⟩
  have := Nat.mul_lt_mul_of_pos_left (show S - b < S by omega) hF
  omega
theorem withdraw_capped_preserves_both (I F S b p : Nat) (hS : 0 < S) (hLe : b ≤ S) (hp : p ≤ (b * I) / S) :
    p ≤ I ∧ I * (S - b) ≤ (I - p) * S ∧ (I + F) * (S - b) ≤ (I - p + F) * S :=
  let ⟨hP, hC, hComb, _⟩ := withdraw_cash_only_preserves_both I F S b hS hLe
  ⟨Nat.le_trans hp hP, Nat.le_trans hC (Nat.mul_le_mul_right _ (by omega)),
    Nat.le_trans hComb (Nat.mul_le_mul_right _ (by omega))⟩
inductive InsPoolStep (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | deposit (I F S amt : Nat) (res : Bool) (hNav : 0 < I + F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + (amt * S) / (I + F), res)
  | donate (I F S amt : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S, res)
  | withdraw (I F S b p : Nat) (res : Bool) (hLt : b < S) (hP : p ≤ (b * I) / S) :
      InsPoolStep maxFrontBps (I, F, S, res) (I - p, F, S - b, res)
  | fronting (I F S fromIns : Nat) (hLe : fromIns ≤ I) (hCap : (F + fromIns) * 10_000 ≤ (I + F) * maxFrontBps) :
      InsPoolStep maxFrontBps (I, F, S, false) (I - fromIns, F + fromIns, S, false)
  | repay (I F S rep : Nat) (res : Bool) (hLe : rep ≤ F) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + rep, F - rep, S, res)
  | resolveSweep (I F S : Nat) (res : Bool) : InsPoolStep maxFrontBps (I, F, S, res) (I, 0, S, true)
abbrev InsPoolTrace (maxFrontBps : Nat) : (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop :=
  Star (InsPoolStep maxFrontBps)
theorem InsPoolTrace.single {maxFrontBps : Nat} {st1 st2 : Nat × Nat × Nat × Bool}
    (h : InsPoolStep maxFrontBps st1 st2) : InsPoolTrace maxFrontBps st1 st2 := Star.snoc (.refl st1) h
theorem InsPoolTrace.trans {maxFrontBps : Nat} {st0 st1 st2 : Nat × Nat × Nat × Bool}
    (h1 : InsPoolTrace maxFrontBps st0 st1) (h2 : InsPoolTrace maxFrontBps st1 st2) :
    InsPoolTrace maxFrontBps st0 st2 := by
  induction h2 with
  | refl => exact h1
  | snoc _ hSt ih => exact Star.snoc ih hSt
def cpiMetaInfo (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Option CpiAccountInfo :=
  ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]?).bind fun m => resolveCpiInfo mem inv m.pubkeyPtr
private structure CashChange where (allowed : UInt64 → UInt64 → Prop) (update : UInt64 → UInt64 → UInt64)
private def credit : CashChange := ⟨fun c a => c.toNat + a.toNat < 2 ^ 64, (· + ·)⟩
private def debit : CashChange := ⟨fun c a => a.toNat ≤ c.toNat, (· - ·)⟩
private def CashChange.contract (change : CashChange) (pid : Pubkey) (handler : VerifyCpiHandler)
    (op : UInt8) (off : UInt64) : Prop :=
  ∀ mem proposed inv info, handler mem inv = (0, proposed) → isProgInv pid mem inv → inv.dataLen = 9 →
    mem inv.dataPtr = op → cpiMetaInfo mem inv 1 = some info → MktOff.size.toNat ≤ info.dataLen.toNat →
    let amount := memReadU64 mem (inv.dataPtr + 1)
    let cash := memReadU64 mem (info.dataPtr + off)
    change.allowed cash amount ∧ memReadU64 proposed (info.dataPtr + off) = change.update cash amount ∧
      memReadU64 proposed (info.dataPtr + MktOff.insFronted) = memReadU64 mem (info.dataPtr + MktOff.insFronted) ∧
      proposed (info.dataPtr + MktOff.status) = mem (info.dataPtr + MktOff.status)
def CoreInsDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  credit.contract percProgId hCpi IxOp.depositInsurance MktOff.insurance
def CoreWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) (op : UInt8) (off : UInt64) : Prop :=
  debit.contract percProgId hCpi op off
abbrev CoreInsWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  CoreWithdrawCpiContract percProgId hCpi IxOp.withdrawInsurance MktOff.insurance
abbrev CoreBufWithdrawCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  CoreWithdrawCpiContract percProgId hCpi IxOp.withdrawBuffer MktOff.buffer
theorem compiled_closeReceipt_auth {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleCloseReceipt input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = 0 ∧
      ((AccountView.dataPtr receipt).toNat + InsRecOff.size.toNat ≤ 2 ^ 64 → (owner + ABI.accLamportsOffset).toNat + 8
      ≤ 2 ^ 64 → (receipt + ABI.accLamportsOffset).toNat + 8 ≤ 2 ^ 64 → spansDisjoint (owner + ABI.accLamportsOffset) 8
      (AccountView.dataPtr receipt + InsRecOff.magic) 4 → spansDisjoint (receipt + ABI.accLamportsOffset) 8
      (AccountView.dataPtr receipt + InsRecOff.magic) 4 → s'.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) =
      MAGIC_CLOSED) := by
  unfold InsuranceModule.handleCloseReceipt at h
  svm_symexec h
  exact ⟨receipt, owner, _, progId, hparse, hreq_2, hreq_3, hreq_5, hreq_6, hreq_7, fun _ _ _ _ _ => by svm_frame_close⟩
def accSlotDisjointFrom (s : SvmState) (acc : AccountView) (p : UInt64) (w : Nat) : Prop :=
  let dl := s.readU64 (acc + ABI.accDataLenOffset)
  STACK_MEM_HI.toNat ≤ acc.toNat ∧ dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
  (acc.toNat + 88 + dl.toNat + MAX_PERMITTED_DATA_INCREASE.toNat ≤ p.toNat ∨ p.toNat + w ≤ acc.toNat)
structure LiquidityLayout (s : SvmState) (pool receipt dex mkt percProg : AccountView)
    (poolViews receiptViews : List AccountView) : Prop where
  poolMem : inAccMem pool (88 + InsPoolOff.size.toNat)
  recMem : inAccMem receipt (88 + InsRecOff.size.toNat)
  mktMem : inAccMem mkt (88 + MktOff.size.toNat)
  percMem : inAccMem percProg 88
  mktDlNW : (s.readU64 (mkt + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  poolRecDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr pool) InsPoolOff.size
  recMktDisj : spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size (AccountView.dataPtr mkt) MktOff.size
  poolMktDisj : spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr mkt) MktOff.size
  percPoolDisj : spansDisjoint percProg 88 (AccountView.dataPtr pool) InsPoolOff.size
  percRecDisj : spansDisjoint percProg 88 (AccountView.dataPtr receipt) InsRecOff.size
  cpiDisjPool : ∀ a ∈ poolViews, accSlotDisjointFrom s a (pool.dataPtr + InsPoolOff.totalShares) 8
  cpiDisjRec : ∀ a ∈ receiptViews, accSlotDisjointFrom s a receipt.dataPtr InsRecOff.size.toNat
  dexMktKeyNe : accKey s dex ≠ accKey s mkt
abbrev InsDepositLayoutOk (s : SvmState) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg :
    AccountView) : Prop :=
  LiquidityLayout s pool receipt dex mkt percProg [dex, mkt, owner, srcTok, mint, vaultPda, tokProg]
    [dex, mkt, owner, srcTok, mint, vaultPda, tokProg]
structure InsWithdrawLayoutOk (s : SvmState) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg :
    AccountView) : Prop extends LiquidityLayout s pool receipt dex mkt percProg [dex, mkt, destTok, mint, vaultPda,
    tokProg] [dex, mkt, pool, destTok, mint, vaultPda, tokProg] where
  poolNotCoreOwned : accOwner s pool ≠ accKey s percProg
end Percolator.Verify.TypedInsuranceSpecs

namespace Percolator.Verify.TypedModuleMathAndIns
open TypedInsuranceSpecs
structure InsLiquidityAccounts where
  (count : UInt64) (pool receipt owner dex market token mint vault tokenProgram core : AccountView)
  (ix : LeanSVM.ByteSlice) (program : Ptr)
def InsLiquidityAccounts.Parsed (a : InsLiquidityAccounts) (input : Ptr) (s : SvmState) : Prop :=
  parseIxOnly input s = .ok (a.count, a.pool, a.ix, a.program) s ∧ 10 ≤ a.count.toNat ∧ 9 ≤ a.ix.len.toNat ∧
  AccountView.nextCursor a.pool s = .ok a.receipt s ∧ AccountView.nextCursor a.receipt s = .ok a.owner s ∧
  AccountView.nextCursor a.owner s = .ok a.dex s ∧ AccountView.nextCursor a.dex s = .ok a.market s ∧
  AccountView.nextCursor a.market s = .ok a.token s ∧ AccountView.nextCursor a.token s = .ok a.mint s ∧
  AccountView.nextCursor a.mint s = .ok a.vault s ∧ AccountView.nextCursor a.vault s = .ok a.tokenProgram s ∧
  AccountView.nextCursor a.tokenProgram s = .ok a.core s
theorem InsLiquidityAccounts.Parsed.unique {a b : InsLiquidityAccounts} {input : Ptr} {s : SvmState}
    (ha : a.Parsed input s) (hb : b.Parsed input s) : a = b := by
  cases a
  cases b
  obtain ⟨hp, -, -, c⟩ := ha
  obtain ⟨hp', -, -, c'⟩ := hb
  grind only [SvmStep.ok.injEq]

def InsLiquidityAccounts.DepositPost (a : InsLiquidityAccounts) (s s' : SvmState) : Prop :=
  let p := a.pool.dataPtr
  let r := a.receipt.dataPtr
  let m := a.market.dataPtr
  let amount := (s.readU64 (a.ix.ptr + 1)).toNat
  let cash := (s.readU64 (m + MktOff.insurance)).toNat
  let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
  let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
  let prior := if s.readU32 (r + InsRecOff.magic) = 0 then 0 else (s.readU64 (r + InsRecOff.shares)).toNat
  let minted := insDepositMintNat total (cash + fronted) amount
  0 < minted ∧ (s'.readU64 (r + InsRecOff.shares)).toNat = prior + minted ∧
  (s'.readU64 (p + InsPoolOff.totalShares)).toNat = (if total = 0 then cash + fronted + amount else total + minted) ∧
  (s'.readU64 (m + MktOff.insurance)).toNat = cash + amount ∧ (s'.readU64 (m + MktOff.insFronted)).toNat = fronted
def InsDepositSpec (input : Ptr) (s s' : SvmState) : Prop :=
  ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
    (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
      s.linkedCalleeProgs = [] →
      CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler → a.DepositPost s s')
end Percolator.Verify.TypedModuleMathAndIns

namespace Percolator.Verify.TypedInsuranceSpecs
open TypedModuleMathAndIns
set_option hygiene false in
local macro "insAccounts% " tok:ident ", " body:term : term =>
  `(∃ (n : UInt64) (pool receipt owner dex mkt $tok:ident mint vaultPda tokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr), $body)
set_option hygiene false in
local macro "cursorChain% " tok:ident ", " rest:term : term =>
  `(AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
    AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
    AccountView.nextCursor mkt s = .ok $tok s ∧ AccountView.nextCursor $tok s = .ok mint s ∧
    AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
    AccountView.nextCursor tokProg s = .ok percProg s ∧ $rest)
set_option hygiene false in
local macro "poolChecks% " rest:term : term =>
  `(s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s pool = readPubkey s progId ∧
    s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
    accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
    accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧ $rest)
theorem LiquidityLayout.spans {s pool rec dex mkt perc ps rs}
    (hL : LiquidityLayout s pool rec dex mkt perc ps rs) :
    SpanValid (AccountView.dataPtr pool) InsPoolOff.size ∧ SpanValid (AccountView.dataPtr rec) InsRecOff.size ∧
      SpanValid (AccountView.dataPtr mkt) MktOff.size :=
  ⟨inAccMem_sub hL.poolMem (by decide), inAccMem_sub hL.recMem (by decide), inAccMem_sub hL.mktMem (by decide)⟩
private def CoreAccountTable (s : SvmState) (p : Ptr) (dex mkt auth token mint vault program : AccountView) :=
  s.readU64 (p + 0) = dex ∧ s.readU64 (p + 8) = mkt ∧ s.readU64 (p + 16) = auth ∧ s.readU64 (p + 24) = token ∧
  s.readU64 (p + 32) = mint ∧ s.readU64 (p + 40) = vault ∧ s.readU64 (p + 48) = program
theorem peel_accs7_alloc {β : Type} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {f : Ptr → SolanaM β}
    {r : β} {s s' : SvmState} (hSpLo : 56 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : (stackAlloc 56 >>= fun accs7 => storeU64 accs7 0 a0 >>= fun _ => storeU64 accs7 8 a1 >>= fun _ =>
      storeU64 accs7 16 a2 >>= fun _ => storeU64 accs7 24 a3 >>= fun _ => storeU64 accs7 32 a4 >>= fun _ =>
      storeU64 accs7 40 a5 >>= fun _ => storeU64 accs7 48 a6 >>= fun _ => f accs7) s = .ok r s') :
    ∃ (accs7 : Ptr) (s1 : SvmState), s1.stackSp.toNat = s.stackSp.toNat - 56 ∧ CfgEq s s1 ∧
      memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) ∧
      CoreAccountTable s1 accs7 a0 a1 a2 a3 a4 a5 a6 ∧ f accs7 s1 = .ok r s' := by
  svm_symexec h 8
  have regs : s₈.stackSp = accs7 ∧ CfgEq s s₈ := by
    subst hs₈ hs₇ hs₆ hs₅ hs₄ hs₃ hs₂ hs₁
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨accs7, s₈, regs.1 ▸ (by omega), regs.2, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h⟩
  all_goals svm_frame_close
private theorem inAccMem_of_slotDisj {s : SvmState} {acc : AccountView} {p : UInt64} {w : Nat}
    (h : accSlotDisjointFrom s acc p w) : inAccMem acc 88 := ⟨h.1, by
  have := h.2.2.1
  omega⟩
private theorem accSlotDisjointFrom.subrange {s : SvmState} {a p q : Ptr} {w n : Nat}
    (h : accSlotDisjointFrom s a p w) (lo : p.toNat ≤ q.toNat) (hi : q.toNat + n ≤ p.toNat + w) :
    accSlotDisjointFrom s a q n :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp (fun l => Nat.le_trans l lo) (fun r => Nat.le_trans hi r)⟩
private theorem accSlotDisjointFrom.field {s : SvmState} {a p off : Ptr} {w : Nat}
    (h : accSlotDisjointFrom s a p w) (valid : inAccMem p w) (fit : off.toNat + 8 ≤ w) :
    accSlotDisjointFrom s a (p + off) 8 :=
  have := valid.2
  have := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
  h.subrange (by omega) (by omega)
private def coreMetas (dex mkt auth token mint vault program : AccountView) : List CpiInvokeAuto.MetaEntry :=
  [(dex, 1, 0), (mkt, 1, 0), (auth, 0, 1), (token, 1, 0), (mint, 0, 0), (vault, 1, 0), (program, 0, 0)]
private def writeCoreCall (buf : Ptr) (pp a0 a1 a2 a3 a4 a5 a6 : AccountView) (op : UInt8) (amt : UInt64) :
    SolanaM Unit :=
  storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amt >>= fun _ =>
  writeMetasList (buf + 40) (coreMetas a0 a1 a2 a3 a4 a5 a6) >>= fun _ =>
  writeInfosList (buf + 152) [a0, a1, a2, a3, a4, a5, a6] >>= fun _ =>
  CPI.writeInstruction buf pp.keyPtr (buf + 40) 7 (buf + 544) 9
private theorem writeMetasList_linked (p : Ptr) (es : List (AccountView × UInt8 × UInt8)) {s t : SvmState}
    (run : writeMetasList p es s = .ok () t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction es generalizing p s with
  | nil =>
    cases run
    rfl
  | cons _ _ ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have hu : u.linkedCalleeProgs = s.linkedCalleeProgs := by
      cases head
      rfl
    exact (ih (p + 16) tail).trans hu
private theorem writeInfosList_linked (p : Ptr) (vs : List AccountView) {s t : SvmState}
    (run : writeInfosList p vs s = .ok () t) : t.linkedCalleeProgs = s.linkedCalleeProgs := by
  induction vs generalizing p s with
  | nil =>
    cases run
    rfl
  | cons _ _ ih =>
    obtain ⟨_, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have hu : u.linkedCalleeProgs = s.linkedCalleeProgs := by
      cases head
      rfl
    exact (ih (p + 56) tail).trans hu
private theorem writeCoreCall_linked {buf : Ptr} {pp a0 a1 a2 a3 a4 a5 a6 : AccountView} {op : UInt8}
    {amt : UInt64} {s u : SvmState} (h : writeCoreCall buf pp a0 a1 a2 a3 a4 a5 a6 op amt s = .ok () u) :
    u.linkedCalleeProgs = s.linkedCalleeProgs := by
  simp only [writeCoreCall, bind_ok_iff] at h
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, h5⟩ := h
  have e1 : s1.linkedCalleeProgs = s.linkedCalleeProgs := by
    cases h1
    rfl
  have e2 : s2.linkedCalleeProgs = s1.linkedCalleeProgs := by
    cases h2
    rfl
  cases h5
  exact (writeInfosList_linked _ _ h4).trans ((writeMetasList_linked _ _ h3).trans (e2.trans e1))
private def CashChange.effects (change : CashChange) (s pre post : SvmState)
    (pool receipt market : AccountView) (off amount : UInt64) : Prop :=
  let cash := s.readU64 (market.dataPtr + off)
  change.allowed cash amount ∧ post.readU64 (market.dataPtr + off) = change.update cash amount ∧
    post.readU64 (market.dataPtr + MktOff.insFronted) = s.readU64 (market.dataPtr + MktOff.insFronted) ∧
    post.readU8 (market.dataPtr + MktOff.status) = s.readU8 (market.dataPtr + MktOff.status) ∧
    post.readU64 (pool.dataPtr + InsPoolOff.totalShares) = pre.readU64 (pool.dataPtr + InsPoolOff.totalShares) ∧
    ∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
      post.readU64 (receipt.dataPtr + roff) = pre.readU64 (receipt.dataPtr + roff)
private theorem marketCpiEffects {s u t s' : SvmState} {buf sp sl off amt : Ptr} {change : CashChange}
    {pool receipt pp a0 mkt a2 a3 a4 a5 a6 : AccountView} {ps : List AccountView} {op : UInt8}
    (layout : LiquidityLayout s pool receipt a0 mkt pp ps [a0, mkt, a2, a3, a4, a5, a6])
    (cover : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], a ∈ ps ∨ a = pool ∧ accOwner s pool ≠ accKey s pp)
    (fit : off.toNat + 8 ≤ MktOff.size.toNat) {reserve : Ptr} (hbuf : buf = s.stackSp - reserve)
    (lo : reserve.toNat < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hr : 560 ≤ reserve.toNat)
    (hW : writeCoreCall buf pp a0 mkt a2 a3 a4 a5 a6 op amt (SymExec.withStackSp s buf) = .ok () u)
    (scT : CpiInvokeAuto.CpiScratchFrame buf s.stackSp s u → CpiInvokeAuto.CpiScratchFrame buf s.stackSp s t)
    (hfr : memEqOutside t.mem u.mem fun x => buf.toNat + 560 ≤ x.toNat ∧ x.toNat < STACK_MEM_HI.toNat)
    (hO : accOwner s mkt = accKey s pp) (hL : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hC : change.contract (accKey s pp) s.cpiHandler op off)
    (hLk : s.linkedCalleeProgs = []) (hTl : t.linkedCalleeProgs = s.linkedCalleeProgs)
    (hI : sysInvokeSignedC buf (buf + 152) 7 sp sl t = .ok 0 s') :
    let inv := decodeCpiInvocation t.mem buf (buf + 152) 7 sp sl t.callerProgramId t.txDataAllocated
    change.effects s s s' pool receipt mkt off amt ∧ isProgInv (accKey s pp) t.mem inv ∧ inv.dataLen = 9 ∧
      t.mem inv.dataPtr = op ∧ memReadU64 t.mem (inv.dataPtr + 1) = amt ∧
      memEqOutside u.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  intro inv
  have ⟨vp, vr, marketSpan⟩ := layout.spans
  have ⟨pL1, pL2⟩ := layout.poolMem
  have mems : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], inAccMem a 88 := fun a ha =>
    inAccMem_of_slotDisj (layout.cpiDisjRec a ha)
  have wins : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], CpiInvokeAuto.AccWindow a := fun a ha => .of_inAccMem (mems a ha)
  simp only [writeCoreCall, bind_ok_iff] at hW
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, h5⟩ := hW
  have b : CpiInvokeAuto.CpiScratchBudget s reserve buf := ⟨⟨Nat.le_of_lt lo, hi⟩, UInt64.lt_iff_toNat_lt.mpr lo, hbuf⟩
  have hB := (b.fit0 hr).2
  have ⟨sc2, ready, _⟩ := b.step_op_u64 (s0 := SymExec.withStackSp s buf)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ (Nat.le_trans (by decide) hr) h1 h2
  let L := CpiInvokeAuto.metasFirstLayout buf (coreMetas a0 mkt a2 a3 a4 a5 a6) [a0, mkt, a2, a3, a4, a5, a6] sp sl
  obtain ⟨wireU, -, scU, fU⟩ := b.marshal_metasFirst_within (L := L) (wAll := 544) (kM := 40) (kI := 152) (wM := 112)
    (wI := 392) pp ⟨buf + 544, 9⟩ (b.fits_metasFirst (Nat.le_trans (by decide : 40 + 16 * 7 + 56 * 7 ≤ 560) hr)
    (by decide : 7 ≤ 255) (by decide : 7 ≤ 255)) sc2 wins rfl rfl rfl rfl rfl (Nat.le_trans (by decide) hr) (by decide)
    (by decide) (by decide) h3 h4 h5
  have hdr := CpiInvokeAuto.IxHdrReady.of_write (b.hi0 (Nat.le_trans (by decide) hr)) h5
  have metasU := wireU.metas
  change decodeCpiMetas u.mem (u.readU64 (buf + 8)) (u.readU64 (buf + 16)).toNat = _ at metasU
  rw [hdr.2.2.1, hdr.2.2.2.1] at metasU
  have wire := CpiInvokeAuto.CpiInvokeSpec.of_slices (L := L) (program := pp) (ix := ⟨buf + 544, 9⟩) (scT scU)
      (.preserve ⟨(by svm_frame_arith : (buf + 40).toNat + 16 * 7 ≤ _), metasU⟩ hfr
        fun x (hx : inSpanNat (buf + 40) (16 * 7) x) => by svm_frame_arith)
      (.preserve ⟨wireU.infosEnd, wireU.infos⟩ hfr
        fun x (hx : inSpanNat (buf + 152) (56 * 7) x) => by svm_frame_arith)
      (hdr.preserve hfr fun x hx => by svm_frame_arith)
  have signed := CpiInvokeAuto.signedCall_of_run (call := L.call) hI
  have above (p : Ptr) (hp : inAccMem p 8) : memReadU64 t.mem p = s.readU64 p :=
    readU64_eq_of_memEqRange (s1 := { t with mem := t.mem }) (Nat.le_of_lt hp.2) fun x hx =>
      wire.above x (Nat.le_trans hi (Nat.le_trans hp.1 hx.1))
  have ⟨kop, kamt⟩ := List.cons.inj (ready.of_eqOn (t := t) fun x (hx : inSpanNat _ 9 x) =>
    (hfr x (by svm_frame_arith)).trans (fU x (by svm_frame_arith))).2
  have hPI : isProgInv (accKey s pp) t.mem inv :=
    (isProgInv_iff_readPubkey _ t inv).mpr (wire.programKey_inAccMem layout.percMem hi)
  have hOp : t.mem inv.dataPtr = op := wire.dataPtr ▸ kop
  have hAmt : memReadU64 t.mem (inv.dataPtr + 1) = amt :=
    wire.dataPtr ▸ u64ToLeBytes_injective ((memReadBytes_8_eq_u64ToLeBytes ..).symm.trans kamt)
  have mM := mems mkt (by simp)
  have dM := (CpiInvokeAuto.AccWindow.field_addrs mM).2.2.2
  have found : resolveKey (cpiInfoKey s.mem) (expectedCpiInfosList s (buf + 152) [a0, mkt, a2, a3, a4, a5, a6])
      (accKey s mkt) = some (expectedCpiInfo s (buf + 152 + 56) mkt) := by
    rw [resolveKey, expectedCpiInfosList, expectedCpiInfosList, List.find?_cons_of_neg, List.find?_cons_of_pos]
    · exact decide_eq_true rfl
    · exact fun e => layout.dexMktKeyNe (of_decide_eq_true e)
  have hMi : cpiMetaInfo t.mem inv 1 = some (expectedCpiInfo s (buf + 152 + 56) mkt) :=
    (wire.lookup_inAccMem hi mM mems (i := 1) (w := 1) (sg := 0) rfl).trans found
  have slot := (layout.cpiDisjRec mkt (by simp)).2.2.1
  have wb (o : UInt64) (fit : o.toNat + 8 ≤ MktOff.size.toNat) := signed.writeback_view_owned_u64 wire hi
    (wins mkt (by simp)) (.of_inAccMem layout.percMem) wins (i := 1) rfl found (by decide) hO (by omega) (off := o)
    (Nat.le_trans fit hL)
  have ⟨ok, cash, front, status⟩ :=
    hC _ _ (L.call.inv t) _ (wire.handler ▸ signed.success) hPI wire.dataLen hOp hMi hL
  dsimp only [expectedCpiInfo] at ok cash front status
  change memReadU64 t.mem ((L.call.inv t).dataPtr + 1) = amt at hAmt
  rw [hAmt, above _ (inAccMem_sub marketSpan fit)] at ok cash
  rw [above _ (inAccMem_sub marketSpan (by decide))] at front
  have sframe : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte L.call t) s.stackSp.toNat s s' :=
    ⟨fun x out => (signed.frame.mem x fun h => out (h.imp (fun h => Nat.lt_of_lt_of_le ((scT scU).sp ▸ h)
      (Nat.le_trans (Nat.le_add_right _ _) hB)) id)).trans (wire.above x (Nat.le_of_not_gt fun h => out (.inl h))),
      ⟨Nat.sub_self _ ▸ Nat.zero_le _, Nat.le_trans signed.frame.stack.2 ((scT scU).sp ▸
        Nat.le_trans (Nat.le_add_right _ _) hB)⟩, signed.frame.slotEq.trans (scT scU).slot⟩
  have hDirect : cpiModeOf t (L.call.inv t) = .direct := by
    unfold cpiModeOf
    rw [hTl, hLk]
    rfl
  have keep (p : Ptr) (hp : inAccMem p 8) (hall : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], accSlotDisjointFrom s a p 8 ∨
      (accOwner s a ≠ accKey s pp ∧ a.toNat + 80 ≤ p.toNat)) : s'.readU64 p = s.readU64 p :=
    (readU64_eq_of_memEqRange (Nat.le_of_lt hp.2) (wire.preserve_window sframe hi (Nat.le_trans hi hp.1) hp.1 wins
      fun a ha x hx => Or.inr <| by
        have ⟨lam, _, _, dat⟩ := CpiInvokeAuto.AccWindow.field_addrs (mems a ha)
        simp only [inSpan, UInt64.reduceToNat] at hx
        rcases hall a ha with ⟨_, _, lim, sep⟩ | ⟨foreign, after⟩
        · exact sep.elim (fun r => CpiInvokeAuto.AccWindow.disjoint_above (s := s) (mems a ha) (by omega) (by omega)
              (mode := cpiModeOf t (L.call.inv t)))
            fun l => CpiInvokeAuto.AccWindow.disjoint_below (s := s) (mems a ha) (by omega) (by omega)
              (mode := cpiModeOf t (L.call.inv t))
        · exact ⟨Or.inr (by omega), Or.inl ⟨wire.not_owned_of_accOwner hi (wins a ha)
            (.of_inAccMem layout.percMem) foreign, hDirect⟩⟩)).symm
  refine ⟨⟨ok, (wb _ fit).trans cash, (wb _ (by decide)).trans front,
    (signed.writeback_view_owned_u8 wire hi (wins mkt (by simp)) (.of_inAccMem layout.percMem) wins (i := 1) rfl found
      (by decide) hO (by omega) (off := MktOff.status) (Nat.lt_of_lt_of_le (by decide) hL)).trans (status.trans
      (wire.above _ (Nat.le_trans hi (inAccMem_sub marketSpan (off := MktOff.status) (w := 1) (by decide)).1))),
    keep _ (inAccMem_sub vp (by decide)) fun a ha => (cover a ha).elim (fun m => Or.inl (layout.cpiDisjPool a m))
      fun ⟨rfl, f⟩ => Or.inr ⟨f, by svm_frame_arith⟩,
    fun roff ho => keep _ (inAccMem_sub vr ho) (fun a ha => Or.inl ((layout.cpiDisjRec a ha).field vr ho))⟩,
    hPI, wire.dataLen, hOp, hAmt, fun x hx => scU.agreeAccMem hi x (Nat.le_of_not_lt hx)⟩
private theorem cpiDepositCore_ok {op : UInt8} {off : UInt64} (fit : off.toNat + 8 ≤ MktOff.size.toNat)
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView} {accs7 : Ptr} {amount : UInt64}
    {s s' : SvmState} (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLink : s.linkedCalleeProgs = [])
    (table : CoreAccountTable s accs7 dex mkt owner srcTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : credit.contract (accKey s percProg) s.cpiHandler op off)
    (h : cpiDepositInsurance percProg accs7 amount op s = .ok () s') :
    credit.effects s s s' pool receipt mkt off amount := by
  unfold cpiDepositInsurance at h
  svm_symexec h 8
  rw [table.1, table.2.1, table.2.2.1, table.2.2.2.1, table.2.2.2.2.1, table.2.2.2.2.2.1, table.2.2.2.2.2.2] at h
  subst hs₁
  replace h : (writeCoreCall buf percProg dex mkt owner srcTok mint vaultPda tokProg op amount >>=
      fun _ => sysInvokeSignedC buf (buf + 152) 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp s buf) = .ok () s' := by
    simpa only [writeCoreCall, coreMetas, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
      UInt64.reduceAdd] using h
  obtain ⟨⟨⟩, u, hW, h⟩ := (bind_ok_iff ..).mp h
  have hUl := writeCoreCall_linked hW
  exact (marketCpiEffects hLayout (fun _ h => Or.inl h) fit hbuf hSpLo hSpHi (by decide)
    hW id (fun _ _ => rfl) hMktOwn hMktLen hCore hLink hUl (signedCall_of_checked h).run).1
private theorem cpiDepositInsurance_ok
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView} {accs7 : Ptr} {amount : UInt64}
    {s s' : SvmState} (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLink : s.linkedCalleeProgs = [])
    (table : CoreAccountTable s accs7 dex mkt owner srcTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiDepositInsurance percProg accs7 amount IxOp.depositInsurance s = .ok () s') :
    credit.effects s s s' pool receipt mkt MktOff.insurance amount :=
  cpiDepositCore_ok (by decide) hSpLo hSpHi hLink table hMktOwn hMktLen hLayout hCore h
private theorem signedBySeeds_one_derive {s : SvmState} {cp : List UInt8} {keyPtr sp : UInt64}
    {seeds : List UInt8} (hNz : sp ≠ 0)
    (hDec : decodeSignerSeedGroup s.mem (s.readU64 sp) (s.readU64 (sp + 8)).toNat = some seeds)
    (h : cpiSignedBySeeds s.mem cp keyPtr sp 1 = true) : pdaDerive seeds cp = memReadBytes s.mem keyPtr 32 := by
  simp [cpiSignedBySeeds, cpiSignedBySeedsLoop, hNz, memReadU64_eq_readU64, hDec, MAX_CPI_SIGNERS] at h
  rw [pdaDerive, List.append_assoc]
  exact h.2.1
theorem systemAllocateInsPoolSigned_pda {sysProg pool : AccountView} {space : UInt64} {mk cd : Ptr}
    {delay : UInt64} {bump : UInt8} {tag : UInt64} {s s' : SvmState}
    (hSpLo : 312 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPool : inAccMem pool 88) (hMk : inAccMem mk 32) (hCd : inAccMem cd 8)
    (hNS : SplTokenSpecs.accCallerSigner s pool = false)
    (h : systemAllocateInsPoolSigned sysProg pool space mk cd delay bump tag s = .ok () s') :
    pdaDerive (u64ToLeBytes tag ++ pubkeyToBytes (readPubkey s mk) ++ u64ToLeBytes (s.readU64 cd) ++
      (if delay = 0 then [] else u64ToLeBytes delay) ++ [bump]) s.callerProgramId =
      pubkeyToBytes (accKey s pool) := by
  unfold systemAllocateInsPoolSigned at h
  svm_symexec h 4
  obtain ⟨⟨⟩, s5, h5, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s6, h6, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s7, h7, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, s8, h8, h⟩ := (bind_ok_iff ..).mp h
  have signed := signedCall_of_checked h
  obtain ⟨-, -, cid5, -, -, -, -, f5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  have f5' : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10) := f5
  obtain ⟨-, -, cid6, -, -, -, -, -, -, -, -, f6⟩ :=
    writeAccountInfo_ok_spec (buf + 56) pool s5 s6 (by svm_frame_arith) h6
  have f6' : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51) := f6
  obtain ⟨-, -, cid7, -, -, k8, k16, -, -, f7⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  have f7' : memEqOutside s7.mem s6.mem (inSpanNat buf 40) := f7
  obtain ⟨cp8, cid8, pv8, -, f8, sd⟩ := poolSeedGroup (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (by svm_frame_arith) hMk hCd ⟨by svm_frame_arith, by svm_frame_arith⟩ h8
  simp only [u64_add_0] at hs₂ hs₃ hs₄
  have orig := CpiInvokeAuto.expectedCpiInfo_congr_window (p := buf + 56) (.of_inAccMem hPool) fun x hx =>
    (by svm_frame_close : memEqOutside s5.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) x (Nat.not_lt.mpr hx)
  have hInf := CpiInvokeAuto.infoCons (u := s8) h6 (by svm_frame_arith) (by svm_frame_close) orig (n := 0) rfl
  have hMet := CpiInvokeAuto.metaCons (u := s8) h5 (by svm_frame_arith) (by svm_frame_close) (n := 0) rfl
  have eMP : s8.readU64 (buf + 8) = buf + 40 := k8 ▸ (by svm_frame_close : s8.readU64 (buf + 8) = s7.readU64 _)
  have eML : s8.readU64 (buf + 16) = 1 := k16 ▸ (by svm_frame_close : s8.readU64 (buf + 16) = s7.readU64 _)
  have entry : (decodeCpiMetas s8.mem (memReadU64 s8.mem (buf + 8)) (memReadU64 s8.mem (buf + 16)).toNat)[0]? =
      some (expectedCpiMeta pool 1 1) := by
    rw [memReadU64_eq_readU64, memReadU64_eq_readU64, eMP, eML, show (1 : UInt64).toNat = 1 from rfl, hMet]
    rfl
  obtain ⟨info, _, rights⟩ := resolveMeta signed.privileges entry
  obtain rfl := List.mem_singleton.mp (hInf.subst (motive := (info ∈ ·)) rights.member)
  have e5 := SplTokenSpecs.writeMeta_callerSlotPrivileges h5
  have e6 := SplTokenSpecs.writeAccountInfo_callerSlotPrivileges h6
  have e7 := SplTokenSpecs.writeInstruction_callerSlotPrivileges h7
  have hPriv : s8.callerSlotPrivileges = s.callerSlotPrivileges := by
    subst hs₄ hs₃ hs₂ hs₁
    exact pv8.trans (e7.trans (e6.trans e5))
  have hAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s8.mem x = s.mem x := fun x hx =>
    (by svm_frame_close : memEqOutside s8.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) x (Nat.not_lt.mpr hx)
  have hW72 : pool.toNat + 72 < 2 ^ 64 := by
    have := hPool.2
    omega
  have hNoSig : (cpiCallerPrivileges s.callerSlotPrivileges s8.mem (expectedCpiInfo s (buf + 56) pool)).1 = false := by
    rw [SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (acc := pool) rfl rfl hPool.1 hW72 hAbv]
    exact hNS
  rw [← hPriv] at hNoSig
  have hSig : cpiSignedBySeeds s8.mem s8.callerProgramId pool.keyPtr (buf + 128 + 80) 1 = true :=
    (rights.signer rfl).resolve_left (Bool.eq_false_iff.mp hNoSig)
  have hD := signedBySeeds_one_derive (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (sd (s₀ := s) (by svm_frame_close)) hSig
  obtain ⟨⟨hMk1, hMk2⟩, ⟨hCd1, hCd2⟩, ⟨hP1, hP2⟩⟩ := And.intro hMk (And.intro hCd hPool)
  have eDl : s7.readU64 (buf + 304) = delay := by svm_frame_close
  have cid : s7.callerProgramId = s.callerProgramId := by
    subst hs₄ hs₃ hs₂ hs₁
    exact cid7.trans (cid6.trans cid5)
  have eKey : memReadBytes s8.mem pool.keyPtr 32 = pubkeyToBytes (accKey s pool) :=
    (memReadBytes_32_eq_pubkeyToBytes ..).trans
      (congrArg pubkeyToBytes (show readPubkey s8 pool.keyPtr = readPubkey s pool.keyPtr by svm_frame_close))
  rwa [eDl, cid8, cid, eKey] at hD
private theorem minShares_deposit_nat (oRS oMin newRec : UInt64) :
    (if oRS == 0 then newRec else if oMin <= newRec then oMin else newRec).toNat =
      if oRS.toNat = 0 then newRec.toNat else min oMin.toNat newRec.toNat := by
  split
  all_goals
    split
    all_goals svm_u64_arith
private theorem cpiTrace_sysGetClock (outPtr : Ptr) : PreservesCpiTrace (LeanSVM.sysGetClock outPtr) := by
  intro s _ s' h
  unfold sysGetClock at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
    · cases h
      rfl
private theorem cpiTrace_leanGetClockSlot : PreservesCpiTrace LeanSVM.getClockSlot := by
  unfold LeanSVM.getClockSlot LeanSVM.getClock
  exact PreservesCpiTrace.bind (PreservesCpiTrace.stackAlloc _) fun _ =>
    PreservesCpiTrace.bind (cpiTrace_sysGetClock _) fun _ =>
      PreservesCpiTrace.bind (PreservesCpiTrace.require _ _) fun _ =>
        PreservesCpiTrace.of_pureM (PureM.rawLoadU64 _)
private theorem cpiTrace_getClockSlot : PreservesCpiTrace InsuranceModule.getClockSlot :=
  fun _ _ _ h => cpiTrace_leanGetClockSlot _ _ _ (ins_getClockSlot_eq _ _ _ h)
private theorem cpiTrace_mulDiv64 (a b d : UInt64) : PreservesCpiTrace (Math.mulDiv64 a b d) := by
  intro s q s' h
  rcases MathSpecs.mulDiv64_state_eq a b d q s s' h with rfl | rfl
  all_goals rfl
private theorem cpiTrace_log64 (a b c d e : UInt64) : PreservesCpiTrace (log64 a b c d e) := by
  intro _ _ _ h
  cases h
  rfl
private theorem ins_clock_cpi {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      u.cpiTrace = s.cpiTrace ∧ f s.slot u = .ok r t := by
  obtain ⟨v, u, hc, hf⟩ := (bind_ok_iff ..).mp run
  obtain ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot room
    ((bind_ok_iff ..).mpr ⟨v, u, ins_getClockSlot_eq v s u hc, hf⟩)
  exact ⟨w, cfgEq_of_swap LinkedCpiAuto.SwapCpiFree.getClockSlot hw, hF, hS,
    cpiTrace_leanGetClockSlot s s.slot w hw, hn⟩
theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      f s.slot u = .ok r t :=
  let ⟨u, hc, hF, hS, _, hf⟩ := ins_clock_cpi room run
  ⟨u, hc, hF, hS, hf⟩
private theorem disjointSlotHeader {s : SvmState} {a q w : UInt64} (h : accSlotDisjointFrom s a q w.toNat) :
    SpanValid a 88 ∧ spansDisjoint a 88 q w := by
  obtain ⟨h1, -, h3, h4⟩ := h
  simp only [SpanValid, spansDisjoint, UInt64.reduceToNat] at *
  exact ⟨⟨h1, by omega⟩, by omega⟩
abbrev moduleWrites (pool receipt : AccountView) (x : Ptr) :=
  inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x
theorem LiquidityLayout.transport {s t : SvmState} {pool receipt dex mkt core : AccountView} {ps rs}
    (hL : LiquidityLayout s pool receipt dex mkt core ps rs) (frame : MemStackOr s t (moduleWrites pool receipt))
    (incl : ps ⊆ rs) (cover : ∀ a ∈ rs, a = pool ∨ a ∈ ps) (dexIn : dex ∈ rs) (mktIn : mkt ∈ rs) :
    LiquidityLayout t pool receipt dex mkt core ps rs ∧ accKey t core = accKey s core ∧
      (∀ a ∈ rs, WireAuto.CpiBufAuto.HdrEq s t a) ∧ AccMemUnchanged s t mkt.dataPtr MktOff.size := by
  unfold moduleWrites at frame
  have poolSpan : SpanValid pool (88 + InsPoolOff.size) := hL.poolMem
  have coreSpan : SpanValid core 88 := hL.percMem
  have ⟨dataSpan, recSpan, marketSpan⟩ := hL.spans
  have ⟨_, _, _, _, _, _, rm, pm, cp, cr, _, _, _⟩ := hL
  have header (a) (ha : a ∈ rs) : WireAuto.CpiBufAuto.HdrEq s t a := by
    obtain ⟨hv, hd⟩ := disjointSlotHeader (w := InsRecOff.size) (hL.cpiDisjRec a ha)
    rcases cover a ha with rfl | h
    · svm_frame_close
    · have := (disjointSlotHeader (w := 8) (hL.cpiDisjPool a h)).2
      svm_frame_close
  refine ⟨⟨hL.poolMem, hL.recMem, hL.mktMem, hL.percMem, (header mkt mktIn).dataLen.symm ▸ hL.mktDlNW,
    hL.poolRecDisj, hL.recMktDisj, hL.poolMktDisj, hL.percPoolDisj, hL.percRecDisj,
    fun a ha => by simpa only [accSlotDisjointFrom, (header a (incl ha)).dataLen] using hL.cpiDisjPool a ha,
    fun a ha => by simpa only [accSlotDisjointFrom, (header a ha).dataLen] using hL.cpiDisjRec a ha,
    (header dex dexIn).key.symm ▸ (header mkt mktIn).key.symm ▸ hL.dexMktKeyNe⟩,
    by svm_frame_close, header, by svm_frame_close⟩
private abbrev recInitShares (s : SvmState) (r : Ptr) : Nat :=
  if s.readU32 (r + InsRecOff.magic) = 0 then 0 else (s.readU64 (r + InsRecOff.shares)).toNat
private abbrev DepPostBody (s s' : SvmState) (pool receipt mkt : AccountView) (ix : LeanSVM.ByteSlice) : Prop :=
  ∃ minted newTotSh : UInt64,
    let amt := (s.readU64 (ix.ptr + 1)).toNat
    let I := (s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat
    let F := (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat
    let S := (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
    let res := decide (s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED)
    let I' := (s'.readU64 (mkt.dataPtr + MktOff.insurance)).toNat
    let F' := (s'.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat
    let S' := (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
    let res' := decide (s'.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED)
    0 < amt ∧ I' = I + amt ∧ F' = F ∧ res' = res ∧ S' = newTotSh.toNat ∧
    (s'.readU64 (receipt.dataPtr + InsRecOff.shares)).toNat = recInitShares s receipt.dataPtr + minted.toNat ∧
    s'.readU64 (receipt.dataPtr + InsRecOff.startSlot) = s.slot ∧
    (s'.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat =
      (if recInitShares s receipt.dataPtr = 0 then recInitShares s receipt.dataPtr + minted.toNat
       else min (s.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat
         (recInitShares s receipt.dataPtr + minted.toNat)) ∧
    ((S = 0 ∧ DEAD_INS_SHARES.toNat < amt ∧ minted.toNat = amt - DEAD_INS_SHARES.toNat ∧
       S' = I + F + amt ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ S' ∧ 0 < S') ∨
     (0 < S ∧ 0 < I + F ∧ 0 < minted.toNat ∧ minted.toNat = (amt * S) / (I + F) ∧ S' = S + minted.toNat ∧
       (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
       (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S))
private theorem peel_receipt_init {β : Type} {pool receipt owner : Ptr} {rMagic : UInt32}
    {f : SolanaM β} {r : β} {s t : SvmState}
    (h : (if rMagic == 0 then do
        SolanaM.require (← AccountView.isSigner receipt) Err.missingRequiredSignature
        CPI.zeroWords (AccountView.dataPtr receipt) 0 (InsRecOff.size >>> 3)
        storeU32 (AccountView.dataPtr receipt) InsRecOff.magic MAGIC_INS_RECPT
        pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.pool) (AccountView.keyPtr pool)
        pubkeyCopy (AccountView.dataPtr receipt + InsRecOff.owner) (AccountView.keyPtr owner)
        f
      else do
        SolanaM.require (rMagic == MAGIC_INS_RECPT) PErr.invalidMagic
        SolanaM.require (← pubkeyEq (AccountView.dataPtr receipt + InsRecOff.pool) (AccountView.keyPtr pool))
          IErr.poolMismatch
        SolanaM.require (← pubkeyEq (AccountView.dataPtr receipt + InsRecOff.owner) (AccountView.keyPtr owner))
          PErr.ownerMismatch
        f) s = .ok r t) :
    ∃ sm : SvmState, StackStep s sm 0 ∧ CfgEq s sm ∧
      (rMagic = 0 → s.readU8 (receipt + ABI.accIsSignerOffset) ≠ 0) ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        SymExec.SymFrame (inSpan (AccountView.dataPtr receipt) InsRecOff.size) s sm ∧
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
          (if rMagic = 0 then 0 else s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) ∧
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares) =
          (if rMagic = 0 then 0 else s.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares))) ∧
      f sm = .ok r t := by
  svm_symexec +split h
  · have hz : CfgEq s s₄ := ⟨(pubkeyCopy_meta hcopy_1).1.trans ((pubkeyCopy_meta hcopy).1.trans
      ((congrArg SvmState.cpiHandler hs₂).trans ((zeroWords_metaPres _ _ _).cpiHandler (s' := s₁) hzero))),
      (pubkeyCopy_link hcopy_1).trans ((pubkeyCopy_link hcopy).trans
        ((congrArg SvmState.linkedCalleeProgs hs₂).trans (LinkPres.zeroWords _ _ _ s () s₁ hzero)))⟩
    refine ⟨s₄, hstack, hz, fun _ => by assumption, fun hv => ?_, h⟩
    have v : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := hv
    have hzs := (zeroWords_spec _ _ s s₁ hv.2 hzero).2.2.2.2.2.2.2.2.1
    simp only [hc, ↓reduceIte]
    exact ⟨by svm_frame_close,
      (show s₄.readU64 _ = s₁.readU64 _ by svm_frame_close).trans (hzs InsRecOff.shares (by decide)),
      (show s₄.readU64 _ = s₁.readU64 _ by svm_frame_close).trans (hzs InsRecOff.minShares (by decide))⟩
  · exact ⟨s, .refl _ _, ⟨rfl, rfl⟩, fun h0 => absurd h0 hc,
      fun _ => ⟨SymExec.SymFrame.refl _ _, by simp [hc]⟩, h⟩

private theorem depositNavOfRun {β : Type} {kind : UInt8} {mData : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s t : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : (depositNav kind mData >>= f) s = .ok r t) :
    ∃ nav u, StackStep s u 8 ∧ CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧
      (kind = 0 →
        let ins := s.readU64 (mData + MktOff.insurance)
        let fronted := s.readU64 (mData + MktOff.insFronted)
        let maxFrontBps := s.readU16 (mData + MktOff.maxFrontBps)
        nav = ins + fronted ∧ ins.toNat + fronted.toNat < 2 ^ 64 ∧
        fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat) ∧
      (kind ≠ 0 → nav = s.readU64 (mData + MktOff.buffer)) ∧
      f nav u = .ok r t := by
  unfold depositNav at h
  by_cases hk : kind == 0
  · simp only [hk, ↓reduceIte] at h
    have hk0 : kind = 0 := beq_iff_eq.mp hk
    have room : StackRoom s 8 := ⟨Nat.le_trans (by decide) hSp.1, hSp.2⟩
    svm_symexec h
    have hMeta := mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv
    refine ⟨_, s₁, hstack, ⟨hMeta.2.2.2.2.2.2.2, LinkPres.mulDiv _ _ _ _ _ _ hmulDiv⟩, hframe,
      fun _ => ?_, fun hne => absurd hk0 hne, h⟩
    have hNav := u64_add_toNat_noWrap hadd
    have e := Nat.mul_le_mul_right 10_000 (UInt64.le_iff_toNat_le.mp hreq)
    rw [hmulDiv_2, hNav] at e
    exact ⟨rfl, hadd, Nat.le_trans e (Nat.div_mul_le_self _ _)⟩
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨nav, s1, hLd, hNext⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hNav, hs1⟩ := (loadU64_ok_iff ..).mp hLd
    rw [hs1] at hNext
    exact ⟨_, s, .refl _ _, ⟨rfl, rfl⟩, .refl _ _, fun h0 => absurd (beq_iff_eq.mpr h0) hk,
      fun _ => hNav, hNext⟩

private theorem depositK_run {k : UInt8} {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (h : InsuranceModule.handleDepositK k input s = .ok () s') :
    insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% srcTok, poolChecks%
      accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      (inAccMem receipt 88 → inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 → AccountView.isSigner receipt s = .ok true s) ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (k = 0 →
        let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
        let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
        let maxFrontBps := s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)
        ins.toNat + fronted.toNat < 2 ^ 64 ∧ fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat) ∧
      (inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
        ∃ nav minted newTotSh : UInt64,
          (k = 0 → nav.toNat = (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
            (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat) ∧
          (k ≠ 0 → nav = s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)) ∧
          DepositPricing (s.readU64 (ix.ptr + 1)).toNat
            (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
            nav.toNat minted.toNat newTotSh.toNat ∧
          (17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat)) ∧
      (∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7) ∧
      (672 < s.stackSp.toNat →
        InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
        s.linkedCalleeProgs = [] →
        credit.contract (accKey s percProg) s.cpiHandler (poolDepositOp k) (poolCashOff k) →
        ∃ minted newTotSh : UInt64,
          let amount := s.readU64 (ix.ptr + 1)
          let nav := if k = 0 then (s.readU64 (mkt.dataPtr + MktOff.insurance)).toNat +
              (s.readU64 (mkt.dataPtr + MktOff.insFronted)).toNat
            else (s.readU64 (mkt.dataPtr + MktOff.buffer)).toNat
          credit.allowed (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)) amount ∧
          s'.readU64 (AccountView.dataPtr mkt + poolCashOff k) =
            credit.update (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)) amount ∧
          s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) =
            s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted) ∧
          s'.readU8 (AccountView.dataPtr mkt + MktOff.status) =
            s.readU8 (AccountView.dataPtr mkt + MktOff.status) ∧
          (s'.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat = newTotSh.toNat ∧
          (s'.readU64 (receipt.dataPtr + InsRecOff.shares)).toNat =
            recInitShares s receipt.dataPtr + minted.toNat ∧
          s'.readU64 (receipt.dataPtr + InsRecOff.startSlot) = s.slot ∧
          (s'.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat =
            (if recInitShares s receipt.dataPtr = 0 then recInitShares s receipt.dataPtr + minted.toNat
             else min (s.readU64 (receipt.dataPtr + InsRecOff.minShares)).toNat
               (recInitShares s receipt.dataPtr + minted.toNat)) ∧
          DepositPricing amount.toNat (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat
            nav minted.toNat newTotSh.toNat ∧
          (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ newTotSh.toNat) := by
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [requireMarketId]
  obtain ⟨nav, s1, hSt1, hCp1, hFr1, hNav0, hNavNe, h⟩ := depositNavOfRun hSp h
  svm_symexec h
  generalize mintTail : (fun x : UInt64 × UInt64 => (match x with | (m, n) => _ : SolanaM Unit)) = afterMint at h
  obtain ⟨minted, newTotSh, s2, hst2, hcp2, hFr2, hMRes, hGrow, h⟩ :
      ∃ (minted newTotal : UInt64) (u : SvmState),
        StackStep s1 u 8 ∧ CfgEq s1 u ∧ SymExec.SymFrame (fun _ => False) s1 u ∧
        DepositPricing (s.readU64 (ix.ptr + 1)).toNat
          (s1.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat nav.toNat minted.toNat newTotal.toNat ∧
        (s1.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ newTotal.toNat ∧
        afterMint (minted, newTotal) u = .ok () s' := by
    have room := hSt1.room_after (need := 8) hSp
    svm_symexec +split h
    · have ha := UInt64.lt_iff_toNat_lt.mp hreq_24
      have hm := u64_sub_toNat_noWrap (Nat.le_of_lt ha)
      refine ⟨_, _, s1, StackStep.refl _ _, ⟨rfl, rfl⟩, SymExec.SymFrame.refl _ _,
        Or.inl ⟨congrArg UInt64.toNat hc, ha, hm, u64_add_toNat_noWrap hadd, ?_⟩,
        by rw [hc]
           exact Nat.zero_le _, h⟩
      rw [u64_add_toNat_noWrap hadd, hm]
      omega
    · obtain ⟨hn, hm, _, _, step, _, _⟩ := mulDiv64_full_spec _ _ _ _ _ _ room hmulDiv
      exact ⟨_, _, s1₁, step, ⟨(mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2,
        LinkPres.mulDiv _ _ _ _ _ _ hmulDiv⟩,
        SymExec.SymFrame.of_mulDiv64 room.1 hmulDiv,
        Or.inr ⟨Nat.pos_of_ne_zero fun hz => hc (UInt64.toNat_inj.mp hz), hn, UInt64.lt_iff_toNat_lt.mp hreq_25, hm,
          u64_add_toNat_noWrap hadd⟩, (u64_add_toNat_noWrap hadd).symm ▸ Nat.le_add_right _ _, h⟩
  rw [← mintTail] at h
  svm_symexec h
  obtain ⟨sm, hsm, hcpm, hSig, hRec, h⟩ := peel_receipt_init h
  have f1 : memEqOutside s1.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have f2 : memEqOutside s2.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have hIx9 : 9 ≤ ix.len.toNat := hreq.2.elim (fun h9 => h9 ▸ by decide)
    (fun h17 => Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp h17))
  have hMinFloor : 17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat := by
    intro hLen
    rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (show (17 : UInt64).toNat ≤ _ from hLen))] at hreq_24
    exact UInt64.le_iff_toNat_le.mp hreq_24
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq.1, hIx9, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5,
    hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_8, hreq_10, hreq_12, hreq_14, hreq_16, hreq_18, hreq_20,
    fun hRM hRD hR0 => ?_, UInt64.lt_iff_toNat_lt.mp hreq_11, fun hk0 => (hNav0 hk0).2, fun hTot => ?_, ?_, ?_⟩
  · rw [← stack_frame_readU32 (inAccMem_sub hRD (by decide)) f2] at hR0
    change SvmStep.ok (s.mem (receipt + ABI.accIsSignerOffset) != 0) s = _
    rw [← f2 _ (Nat.not_lt.mpr (inAccMem_sub hRM (off := ABI.accIsSignerOffset) (w := 1) (by decide)).1)]
    exact congrArg (SvmStep.ok · s) (bne_iff_ne.mpr (hSig hR0))
  · refine ⟨nav, minted, newTotSh, fun hk0 => (congrArg UInt64.toNat (hNav0 hk0).1).trans
      (u64_add_toNat_noWrap (hNav0 hk0).2.1), hNavNe, ?_, hMinFloor⟩
    rwa [stack_frame_readU64 hTot f1] at hMRes
  · svm_symexec h using [InsuranceModule.getClockSlot, takeAllocation]
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, rfl⟩ := SvmStep.ok.inj hLog
    exact deposit_cpi_trace (s' := sCpi) hCpi
  · intro hSpLo hL hLink hCore
    have hSpm : StackRoom sm 657 := ((hSt1.trans hst2).trans hsm).room_after ⟨hSpLo, hSp.2⟩
    obtain ⟨vP, vR, marketSpan⟩ := hL.spans
    obtain ⟨hF3, hRsh, hRmin⟩ := hRec vR
    svm_symexec h using [ins_clock, peel_accs7_alloc]
    have d := hL.poolRecDisj
    have hS0 : sm₈.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = newTotSh := by svm_frame_close
    have hR0 : sm₈.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
        sm.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) + minted := by svm_frame_close
    have hStart0 : sm₈.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = sm.slot := by svm_frame_close
    obtain ⟨⟨⟩, sCpi, hCpi, hLog⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, hs'⟩ := SvmStep.ok.inj hLog
    have hMS8 : MemStackOr s sm₈ (moduleWrites pool receipt) := by
      unfold moduleWrites
      svm_frame_close
    obtain ⟨hL', e1, headers, market⟩ := LiquidityLayout.transport hL hMS8 (fun _ h => h) (fun _ h => Or.inr h)
      (by simp) (by simp)
    have mh := headers mkt (by simp)
    obtain ⟨lo7, hi7⟩ := hstack.room_after (need := 617) hSpm
    have ecp : CfgEq s sm₇ := by
      simp only [hsm₇, hsm₆, hsm₅, hsm₄, hsm₃, hsm₂, CfgEq, writeU64_cpi, writeU32_cpi, writeU64_link,
        writeU32_link]
      exact ⟨hgetClockSlot.1.trans (hcpm.1.trans (hcp2.1.trans hCp1.1)),
        hgetClockSlot.2.trans (hcpm.2.trans (hcp2.2.trans hCp1.2))⟩
    have hLink8 : sm₈.linkedCalleeProgs = [] := hstackAlloc_1.2.trans (ecp.2.trans hLink)
    obtain ⟨hNW2, hI, hFr, hSt, hP, hR⟩ := cpiDepositCore_ok (poolCashOff_fit k) (by omega) (by omega) hLink8
      hstackAlloc_3 (mh.owner.trans (hreq_16.trans e1.symm)) (mh.dataLen ▸ hreq_17) hL'
      (e1 ▸ hstackAlloc_1.1 ▸ ecp.1 ▸ hCore) hCpi
    have logEq := readsOfMemEq (show s'.mem = sCpi.mem from (congrArg SvmState.mem hs').symm)
    rw [← market.readU64 (off := poolCashOff k) marketSpan (poolCashOff_fit k)] at hNW2 hI
    have hS' := congrArg UInt64.toNat (((logEq _).1).trans (hP.trans hS0))
    have hR' (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) := ((logEq _).1).trans (hR roff ho)
    rw [stack_frame_readU32 (inAccMem_sub vR (by decide)) f2, stack_frame_readU64 (inAccMem_sub vR (by decide)) f2]
      at hRsh hRmin
    rw [stack_frame_readU64 (inAccMem_sub vP (by decide)) f1] at hMRes hGrow
    have hNavEq : nav.toNat = if k = 0 then (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
        (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat else
        (s.readU64 (AccountView.dataPtr mkt + MktOff.buffer)).toNat := by
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]
        exact (congrArg UInt64.toNat (hNav0 hk0).1).trans (u64_add_toNat_noWrap (hNav0 hk0).2.1)
      · simp only [hk0, ↓reduceIte, hNavNe hk0]
    refine ⟨minted, newTotSh, hNW2, ((logEq _).1).trans hI,
      ((logEq _).1).trans (hFr.trans (market.readU64 marketSpan (by decide)).symm),
      ((logEq _).2).trans (hSt.trans (market.readU8 marketSpan (by decide)).symm),
      hS', ?_, ?_, ?_, hNavEq ▸ hMRes, hGrow⟩
    · rw [hR' InsRecOff.shares (by decide), hR0, u64_add_toNat_noWrap hadd, hRsh]
      split
      all_goals rfl
    · rw [hR' InsRecOff.startSlot (by decide), hStart0, hF3.slotEq, hFr2.slotEq, hFr1.slotEq]
    · rw [hR' InsRecOff.minShares (by decide), stack_frame_readU64 (inAccMem_sub vR (by decide)) hstackAlloc_2, hsm₇,
        SvmState.readU64_writeU64_same, minShares_deposit_nat, u64_add_toNat_noWrap hadd, hRsh, hRmin]
      by_cases hM0 : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0
      all_goals simp [recInitShares, hM0]

private theorem depositRun {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    (insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% srcTok, poolChecks%
      accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
      s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
      (inAccMem receipt 88 → inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
        s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = 0 → AccountView.isSigner receipt s = .ok true s) ∧
      0 < (s.readU64 (ix.ptr + 1)).toNat ∧ (let amount := s.readU64 (ix.ptr + 1)
        let ins := s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)
        let fronted := s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)
        let maxFrontBps := s.readU16 (AccountView.dataPtr mkt + MktOff.maxFrontBps)
        ins.toNat + fronted.toNat < 2 ^ 64 ∧ fronted.toNat * 10_000 ≤ (ins.toNat + fronted.toNat) * maxFrontBps.toNat ∧
        (inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
         let totSh := s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
         let nav := ins.toNat + fronted.toNat
         ∃ minted newTotSh : UInt64,
           ((totSh = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧ minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧
             newTotSh.toNat = nav + amount.toNat ∧ DEAD_INS_SHARES.toNat + minted.toNat ≤ newTotSh.toNat) ∨
           (0 < totSh.toNat ∧ 0 < nav ∧ 0 < minted.toNat ∧
             minted.toNat = (amount.toNat * totSh.toNat) / nav ∧ newTotSh.toNat = totSh.toNat + minted.toNat)) ∧
           (17 ≤ ix.len.toNat → (s.readU64 (ix.ptr + 9)).toNat ≤ minted.toNat)) ∧
        ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7)) ∧
    (672 < s.stackSp.toNat →
      (insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
        cursorChain% srcTok, poolChecks%
        accOwner s mkt = accKey s percProg ∧ s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
        (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
          s.linkedCalleeProgs = [] →
          CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler → DepPostBody s s' pool receipt mkt ix)) ∧
      (∃ a : InsLiquidityAccounts, a.Parsed input s ∧
        (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
          s.linkedCalleeProgs = [] →
          CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler →
          a.DepositPost s s' ∧
          s'.readU8 (AccountView.dataPtr a.market + MktOff.status) =
            s.readU8 (AccountView.dataPtr a.market + MktOff.status)))) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hSig, hPO, hPM, hPP, hPMkt, hMO, hMM, hMA, hRSig, hAmt, hBnds,
    hPrice, hTr, hTail⟩ := depositK_run hSp (runOfPoolKind (g := handleDepositK) hK h)
  obtain ⟨hNav, hFr⟩ := hBnds rfl
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hSig, hPO, hPM, hPP, hPMkt, hMO, hMM, hMA, hRSig, hAmt,
    hNav, hFr, fun hTot => ?_, hTr⟩, fun hSpLo => ?_⟩
  · obtain ⟨nav, minted, newTotSh, hN, _, hDP, hMin⟩ := hPrice hTot
    exact ⟨minted, newTotSh, hN rfl ▸ hDP.imp (fun ⟨hz, hr⟩ => ⟨UInt64.toNat_inj.mp hz, hr⟩) id, hMin⟩
  · have depFacts : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
        s.linkedCalleeProgs = [] → CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler →
        DepPostBody s s' pool receipt mkt ix ∧
        s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = s.readU8 (AccountView.dataPtr mkt + MktOff.status) := by
      intro hL hLk hCore
      obtain ⟨minted, newTotSh, hNW2, hI, hFr, hSt, hS', hR', hStart, hMin, hMRes, _⟩ :=
        hTail hSpLo hL hLk hCore
      have hI' := (congrArg UInt64.toNat hI).trans (u64_add_toNat_noWrap hNW2)
      rw [poolCashOff_zero] at hI'
      refine ⟨⟨minted, newTotSh, hAmt, hI', congrArg UInt64.toNat hFr,
        congrArg (fun x => decide (x = STATUS_RESOLVED)) hSt, hS', hR', hStart, hMin, ?_⟩, hSt⟩
      simp only [ite_true, congrArg UInt64.toNat hFr, hS',
        congrArg (fun x => decide (x = STATUS_RESOLVED)) hSt] at hMRes ⊢
      refine hMRes.imp (fun ⟨z, g, e, t, dd⟩ => ⟨z, g, e, t, dd, by omega⟩) fun ⟨sp, np, mp, e, t⟩ => ?_
      have ⟨hComb, hCash⟩ := deposit_at_combined_nav_preserves_both _ _ _ (s.readU64 (ix.ptr + 1)).toNat np sp
      rw [← e, ← t, Nat.add_right_comm] at hComb
      rw [← e, ← t] at hCash
      rw [← hI'] at hComb hCash
      exact ⟨sp, np, mp, e, t, fun _ => t ▸ e ▸ hI'.symm ▸ .deposit _ _ _ _ _ np, hComb, hCash⟩
    refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hSig, hPO, hPM, hPP, hPMkt, hMO, hMM,
      fun hL hLk hCore => (depFacts hL hLk hCore).1⟩,
      ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
        ⟨hP, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩, fun hL hLk hCore => ?_⟩⟩
    obtain ⟨⟨_, _, _, hI', hF', _, _, hR', _, _, hM⟩, hSt'⟩ := depFacts hL hLk hCore
    refine ⟨?_, hSt'⟩
    dsimp only [InsLiquidityAccounts.DepositPost]
    rcases hM with ⟨hz, _, hMEq, hNT, _, _⟩ | ⟨hPos, hNavPos, hMPos, hMEq, hNT, _⟩
    · simp only [insDepositMintNat, hz, ite_true, ← hMEq]
      exact ⟨by omega, hR', hNT, hI', hF'⟩
    · simp only [insDepositMintNat, Nat.ne_of_gt hPos, Nat.ne_of_gt hNavPos, ite_false, ← hMEq]
      exact ⟨hMPos, hR', hNT, hI', hF'⟩
theorem compiled_deposit_pricing_and_cpi {input : Ptr} {s s' : SvmState} (hSp : MathSpecs.StackRoom s 16)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% ((depositRun hSp hK h).1) := (depositRun hSp hK h).1
theorem compiled_insDeposit_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% (((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).1) := ((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).1
theorem depositSpec_of_run {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    type_of% (((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).2) := ((depositRun ⟨by omega, hSpHi⟩ hK h).2 hSpLo).2
theorem compiled_deposit_minShares_and_latest_startSlot {input : Ptr} {s s' : SvmState}
    (hSpLo : 672 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    insAccounts% srcTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% srcTok,
      (InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg →
      s.linkedCalleeProgs = [] →
      CoreInsDepositCpiContract (accKey s percProg) s.cpiHandler → ∃ minted : UInt64,
        let prior := recInitShares s (AccountView.dataPtr receipt)
        let oldMin := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat
        let newBal := prior + minted.toNat
        s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = newBal ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat =
          (if prior = 0 then newBal else min oldMin newBal) ∧
        (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.minShares)).toNat ≤ newBal) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hP, _, _, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, _, _, _, _, _, _, _, hRef⟩ :=
    compiled_insDeposit_refines_insPoolStep hSpLo hSpHi hK h
  refine ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP,
    hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, fun hLay hLk hCore => ?_⟩
  obtain ⟨minted, _, _, _, _, _, _, hRec, hStart, hMin, _⟩ := hRef hLay hLk hCore
  refine ⟨minted, hStart, hRec, hMin, hMin ▸ ?_⟩
  split
  all_goals omega
private theorem exitCapOfRun {β : Type} {rData : Ptr} {delay burn : UInt64} {f : UInt64 → SolanaM β} {r : β}
    {s t : SvmState} (room : StackRoom s 49) (run : (exitCapLimit rData delay burn >>= f) s = .ok r t) :
    ∃ c u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 48 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧
      (delay = 0 → c = 0xFFFFFFFFFFFFFFFF) ∧ (inAccMem rData InsRecOff.size.toNat → 0 < delay.toNat →
        0 < (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        burn.toNat ≤ (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (rData + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat ∧
        c.toNat = MathSpecs.floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧ f c u = .ok r t := by
  unfold exitCapLimit at run
  svm_symexec +split run using [ins_clock_cpi]
  · refine ⟨_, _, hframe, hstack,
    ⟨(mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2.trans hgetClockSlot.1,
      (LinkPres.mulDiv _ _ _ _ _ _ hmulDiv).trans hgetClockSlot.2⟩,
      (cpiTrace_mulDiv64 _ _ _ _ _ _ hmulDiv).trans hgetClockSlot_1,
      fun h0 => absurd (h0 ▸ hc) (by decide), fun (hv : SpanValid rData InsRecOff.size) _ =>
      ⟨hmulDiv_1, UInt64.le_iff_toNat_le.mp hreq_1, UInt64.le_iff_toNat_le.mp hreq_2, ?_⟩, run⟩
    rwa [show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by svm_frame_close] at hmulDiv_2
  · exact ⟨_, _, .refl _ _, .refl _ _, ⟨rfl, rfl⟩, rfl, fun _ => rfl,
      fun _ hGt => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hGt) hc, run⟩
private theorem commitExitFrame {β : Type} {rData : Ptr} {delay burn cap : UInt64} {f : Unit → SolanaM β} {r : β}
    {s t : SvmState} (run : (commitExitQueue rData delay burn cap >>= f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (SymExec.WSpan (rData + InsRecOff.pendingWithdrawShares) 40) s u ∧
      StackStep s u 0 ∧ CfgEq s u ∧ (SpanValid rData InsRecOff.size → 0 < delay.toNat →
        u.readU64 (rData + InsRecOff.pendingWithdrawShares) =
          s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn ∧
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn = 0 →
          u.readU64 (rData + InsRecOff.withdrawRequestSlot) = 0 ∧
          u.readU64 (rData + InsRecOff.withdrawUnlockSlot) = 0 ∧ u.readU64 (rData + InsRecOff.exitCapPayout) = 0) ∧
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn ≠ 0 →
          u.readU64 (rData + InsRecOff.withdrawRequestSlot) = s.readU64 (rData + InsRecOff.withdrawRequestSlot) ∧
          u.readU64 (rData + InsRecOff.withdrawUnlockSlot) = s.readU64 (rData + InsRecOff.withdrawUnlockSlot) ∧
          u.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 (rData + InsRecOff.exitCapPayout) - cap)) ∧
      f () u = .ok r t := by
  unfold commitExitQueue at run
  svm_symexec +split run
  · exact ⟨_, by svm_frame_close, hstack, ⟨by simp only [hs₄, hs₃, hs₂, hs₁, writeU64_cpi],
      by simp only [hs₄, hs₃, hs₂, hs₁, writeU64_link]⟩, fun hv _ =>
      ⟨by svm_frame_close, fun _ => ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close⟩,
      fun h => absurd hc_1 h⟩, run⟩
  · exact ⟨_, by svm_frame_close, hstack, ⟨by simp only [hs₂, hs₁, writeU64_cpi],
      by simp only [hs₂, hs₁, writeU64_link]⟩, fun hv _ =>
      ⟨by svm_frame_close, fun h => absurd h hc_1, fun _ => ⟨by svm_frame_close, by svm_frame_close, by
        rw [hs₂, SvmState.readU64_writeU64_same, show s₁.readU64 (rData + InsRecOff.exitCapPayout) = s.readU64 _ by
          svm_frame_close]⟩⟩, run⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl⟩, fun _ h => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr h) hc, run⟩
private theorem peel_optLoadBool {β : Type} {c : Bool} {m off : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s s' : SvmState} (h : (if c = true then loadU64 m off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if c = true then s.readU64 (m + off) else 0) s = .ok r s' := by
  cases c
  · simpa only [Bool.false_eq_true, ↓reduceIte, pure_bind] using h
  · simp only [↓reduceIte] at h ⊢
    exact SvmPeel.bind_loadU64_ok h
private theorem withdrawCooldown {β : Type} {s t : SvmState} {rData : Ptr} {cd : UInt64} {f : SolanaM β} {r : β}
    (room : 41 ≤ s.stackSp.toNat) (h : (do
      if cd > 0 then
        let curSlot ← InsuranceModule.getClockSlot
        let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
        let unlockSlot ← checkedAdd64 depSlot cd
        SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
      f) s = .ok r t) :
    ∃ u, SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧ CfgEq s u ∧ u.cpiTrace = s.cpiTrace ∧
      (0 < cd.toNat → (u.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + cd.toNat ≤ s.slot.toNat) ∧
      f u = .ok r t := by
  svm_symexec +split h using [ins_clock_cpi]
  · exact ⟨s₁, hframe, hstack, hgetClockSlot, hgetClockSlot_1,
      fun _ => u64_add_toNat_noWrap hadd ▸ UInt64.le_iff_toNat_le.mp hreq, h⟩
  · exact ⟨s, .refl _ _, .refl _ _, ⟨rfl, rfl⟩, rfl,
      fun hp => absurd ((UInt64.lt_iff_toNat_lt (a := 0)).mpr hp) hc, h⟩
private theorem withdrawPost {I S b p r I' S' r' : UInt64} {F F' : Nat} {res res' : Bool} {W : Prop} (hS : 0 < S.toNat)
    (hb : b.toNat ≤ r.toNat) (hr : r.toNat ≤ S.toNat) (hp : p.toNat ≤ b.toNat * I.toNat / S.toNat) (hI : I' = I - p)
    (hF : F' = F) (hS' : S' = S - b) (hres : res' = res) (hR : r' = r - b) (hW : W) :
    p.toNat ≤ I.toNat ∧ I'.toNat = I.toNat - p.toNat ∧ F' = F ∧ S'.toNat = S.toNat - b.toNat ∧ res' = res ∧
      r'.toNat = r.toNat - b.toNat ∧ W ∧ (b.toNat < S.toNat →
        (∀ m : Nat, InsPoolStep m (I.toNat, F, S.toNat, res) (I'.toNat, F', S'.toNat, res')) ∧
        I.toNat * S'.toNat ≤ I'.toNat * S.toNat ∧ (I.toNat + F) * S'.toNat ≤ (I'.toNat + F') * S.toNat) := by
  have ⟨hpI, h1, h2⟩ := withdraw_capped_preserves_both I.toNat F S.toNat b.toNat p.toNat hS (Nat.le_trans hb hr) hp
  subst hI hF hS' hres hR
  rw [u64_sub_toNat_noWrap hpI, u64_sub_toNat_noWrap (Nat.le_trans hb hr), u64_sub_toNat_noWrap hb]
  exact ⟨hpI, rfl, rfl, rfl, rfl, rfl, hW, fun hlt => ⟨fun _ => .withdraw _ _ _ _ _ _ hlt hp, h1, h2⟩⟩
private theorem cappedPayout {a b c : UInt64} (h : (if a ≤ b then a else b) = c) :
    c.toNat ≤ a.toNat ∧ c.toNat ≤ b.toNat ∧ (b = 0xFFFFFFFFFFFFFFFF → c = a) := by
  subst c
  split
  all_goals svm_u64_arith
private theorem withdrawLayoutAfterWrites {s t : SvmState}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView}
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (moduleWrites pool receipt)) :
    InsWithdrawLayoutOk t pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ∧
      accKey t percProg = accKey s percProg ∧ WireAuto.CpiBufAuto.HdrEq s t mkt ∧
      AccMemUnchanged s t mkt.dataPtr MktOff.size :=
  let ⟨layout, key, hdr, market⟩ := hL.toLiquidityLayout.transport hF
    ((List.Sublist.refl _).cons pool |>.cons_cons mkt |>.cons_cons dex |>.subset) (by simp_all) (by simp) (by simp)
  ⟨⟨layout, fun e => hL.poolNotCoreOwned ((hdr pool (by simp)).owner.symm.trans (e.trans key))⟩,
    key, hdr mkt (by simp), market⟩
private abbrev PoolWithdrawalInvocation (s : SvmState) (percProg mkt pool : AccountView) (op : UInt8)
    (tag payout : UInt64) : Prop :=
  ∃ (sCpi : SvmState) (inv : CpiInvocation), isProgInv (accKey s percProg) sCpi.mem inv ∧ inv.dataLen = 9 ∧
    sCpi.mem inv.dataPtr = op ∧ memReadU64 sCpi.mem (inv.dataPtr + 1) = payout ∧ inv.seedsLen = 1 ∧
    decodeSignerSeedGroup sCpi.mem (memReadU64 sCpi.mem inv.seedsPtr) (memReadU64 sCpi.mem (inv.seedsPtr + 8)).toNat =
      some (poolSignerBytes tag (accKey s mkt) (s.readU64 (pool.dataPtr + InsPoolOff.cooldownSlots))
        (s.readU64 (pool.dataPtr + InsPoolOff.withdrawDelaySlots)) (s.readU8 (pool.dataPtr + InsPoolOff.bump)))
private theorem signedWithdrawal {s t u : SvmState} {k : UInt8}
    {pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView} {accs7 payout : UInt64}
    (hLink : t.linkedCalleeProgs = [])
    (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
    (hF : MemStackOr s t (moduleWrites pool receipt)) (hSp : 736 < t.stackSp.toNat)
    (hSp' : t.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hCp : t.cpiHandler = s.cpiHandler)
    (hA : CoreAccountTable t accs7 dex mkt pool destTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k))
    (h : cpiWithdrawInsurance percProg accs7 payout mkt.keyPtr (pool.dataPtr + InsPoolOff.cooldownSlots)
      (pool.dataPtr + InsPoolOff.withdrawDelaySlots) (t.readU8 (pool.dataPtr + InsPoolOff.bump))
      (poolWithdrawOp k) (poolTag k) t = .ok () u) :
    debit.effects s t u pool receipt mkt (poolCashOff k) payout ∧
    PoolWithdrawalInvocation s percProg mkt pool (poolWithdrawOp k) (poolTag k) payout := by
  have hFu := hF
  unfold moduleWrites at hFu
  obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
  have hD5 := hL.poolRecDisj
  have e4 : t.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) := by svm_frame_close
  have e5 : t.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) := by svm_frame_close
  have e6 : t.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) =
      s.readU8 (AccountView.dataPtr pool + InsPoolOff.bump) := by svm_frame_close
  obtain ⟨hL', hKc, hHm, hU⟩ := withdrawLayoutAfterWrites hL hF
  let cooldownPtr := AccountView.dataPtr pool + InsPoolOff.cooldownSlots
  let delayPtr := AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots
  have hCdMem : inAccMem cooldownPtr 8 := inAccMem_sub hvP (by decide)
  have hDelMem : inAccMem delayPtr 8 := inAccMem_sub hvP (by decide)
  unfold cpiWithdrawInsurance at h
  svm_symexec h 8
  rw [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2] at h
  subst ht₁
  replace h : (writeCoreCall buf percProg dex mkt pool destTok mint vaultPda tokProg (poolWithdrawOp k) payout >>=
      fun _ => writeInsPoolPdaSeedsD (buf + 560) mkt.keyPtr cooldownPtr delayPtr
        (t.readU8 (AccountView.dataPtr pool + InsPoolOff.bump)) (poolTag k) >>= fun _ =>
      sysInvokeSignedC buf (buf + 152) 7 (buf + 640) 1 >>= fun rc => SolanaM.require (rc == 0) rc)
      (SymExec.withStackSp t buf) = .ok () u := by
    simpa only [writeCoreCall, coreMetas, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
      UInt64.reduceAdd] using h
  obtain ⟨⟨⟩, prepared, hW, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨⟨⟩, callState, hS, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨sc, -, -, hLkC, sf, sd⟩ := poolSeedGroup (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (by svm_frame_arith) (inAccMem_sub (off := ABI.accKeyOffset) hL'.mktMem (by decide)) hCdMem
    ⟨Nat.le_trans (by svm_frame_arith) hDelMem.1, hDelMem.2⟩ hS
  have hUl := writeCoreCall_linked hW
  obtain ⟨⟨hLe, hI, hFr, hSt, hPo, hRe⟩, prog, len, opEq, amount, pre⟩ := marketCpiEffects hL'.toLiquidityLayout
    (fun a ha => by simpa [or_comm, or_left_comm, hL'.poolNotCoreOwned] using ha) (off := poolCashOff k)
    (poolCashOff_fit k) hbuf hSp hSp' (by decide) hW (sc (by svm_frame_arith) (by svm_frame_arith))
    (fun x hx => sf x (by svm_frame_arith))
    (hHm.owner.trans (hMktOwn.trans hKc.symm)) (hHm.dataLen ▸ hMktLen) (hKc ▸ hCp ▸ hCore) hLink
    (hLkC.trans hUl) (signedCall_of_checked h).run
  have hk3 : prepared.readU64 delayPtr = t.readU64 delayPtr := stack_frame_readU64 hDelMem pre
  rw [← hU.readU64 hvM (poolCashOff_fit k)] at hLe hI
  rw [← hU.readU64 hvM (by decide)] at hFr
  rw [← hU.readU8 hvM (by decide)] at hSt
  refine ⟨⟨hLe, hI, hFr, hSt, hPo, hRe⟩, callState, _, hKc ▸ prog, len, opEq, amount, rfl, ?_⟩
  rw [← hHm.key, ← e4, ← e5, ← e6, ← hk3]
  simpa only [decodeCpiInvocation, memReadU64_eq_readU64, u64_add_assoc, UInt64.reduceAdd, cooldownPtr, delayPtr,
    show accKey t mkt = readPubkey t (mkt + ABI.accKeyOffset) from rfl] using sd pre
private abbrev WithdrawConsumeBody (s s' : SvmState) (receipt : AccountView) (ix : LeanSVM.ByteSlice) : Prop :=
  let r := AccountView.dataPtr receipt
  let burn := s.readU64 (ix.ptr + 1)
  let pend := s.readU64 (r + InsRecOff.pendingWithdrawShares)
  let xCap := s.readU64 (r + InsRecOff.exitCapPayout)
  burn.toNat ≤ pend.toNat ∧ s'.readU64 (r + InsRecOff.pendingWithdrawShares) = pend - burn ∧
  (pend = burn → s'.readU64 (r + InsRecOff.withdrawRequestSlot) = 0 ∧
    s'.readU64 (r + InsRecOff.withdrawUnlockSlot) = 0 ∧ s'.readU64 (r + InsRecOff.exitCapPayout) = 0) ∧
  (pend ≠ burn → s'.readU64 (r + InsRecOff.withdrawRequestSlot) = s.readU64 (r + InsRecOff.withdrawRequestSlot) ∧
    s'.readU64 (r + InsRecOff.withdrawUnlockSlot) = s.readU64 (r + InsRecOff.withdrawUnlockSlot) ∧
    (s'.readU64 (r + InsRecOff.exitCapPayout)).toNat =
      xCap.toNat - MathSpecs.floorMulDiv burn.toNat xCap.toNat pend.toNat)
private theorem withdrawalRun {input : Ptr} {k : UInt8} {s s' : SvmState}
    {cashOff tag : UInt64} {op : UInt8} {contract : Pubkey → VerifyCpiHandler → Prop}
    (offEq : cashOff = poolCashOff k) (opEq : op = poolWithdrawOp k) (tagEq : tag = poolTag k)
    (contractEq : contract = fun pid handler => CoreWithdrawCpiContract pid handler op cashOff)
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    (∃ (n : UInt64) (pool receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ AccountView.nextCursor pool s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
        0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
        0 < (s.readU64 (ix.ptr + 1)).toNat ∧ (s.readU64 (ix.ptr + 1)).toNat ≤
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat ∧
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat ≤ s.slot.toNat)) ∧
    (insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market)) ∧
    (insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% destTok, poolChecks%
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       s.linkedCalleeProgs = [] → contract (accKey s percProg) s.cpiHandler → ∃ payout : UInt64,
       let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let dly := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I' := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F' := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S' := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
       (0 < cd → (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
       (payout.toNat ≤ mulDivNat burn I S ∧ (dly = 0 → payout.toNat = mulDivNat burn I S) ∧
        (0 < dly → payout.toNat ≤ mulDivNat burn xCap pend)) ∧ payout.toNat ≤ I ∧
       I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout) ∧
       (burn < S → (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S))) ∧
    (insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       s.linkedCalleeProgs = [] → contract (accKey s percProg) s.cpiHandler →
       0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
       WithdrawConsumeBody s s' receipt ix)) ∧
    (insAccounts% destTok, parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧ 9 ≤ ix.len.toNat ∧
      cursorChain% destTok, poolChecks%
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       s.linkedCalleeProgs = [] → contract (accKey s percProg) s.cpiHandler → ∃ payout : UInt64,
       let burn := (s.readU64 (ix.ptr + 1)).toNat
       let dly := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let S := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let I' := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       (payout.toNat = if dly = 0 then mulDivNat burn I S
          else min (mulDivNat burn I S) (mulDivNat burn xCap pend)) ∧
       payout.toNat ≤ I ∧ I' = I - payout.toNat ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout))) := by
  subst cashOff op tag contract
  replace h := runOfPoolKind (g := handleWithdrawK) hK h
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := withdrawMinRead h
  svm_symexec h
  obtain ⟨sA, hFA, hStA, hCpA, hCt, hCdOk, h⟩ := withdrawCooldown (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [exitCapOfRun]
  have hM : memEqOutside sA.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  refine ⟨⟨n, pool, receipt, owner, ix, progId, hparse, hcursor, hcursor_1, hreq_3, fun hPM hRM hD => ?_⟩, ?_⟩
  · have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hRM (by decide)
    have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
    simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM] at hexitCapLimit_3
    obtain ⟨-, hLe, hSl, -⟩ := hexitCapLimit_3 hvR hD
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_16, hLe, hFA.slotEq ▸ hSl⟩
  replace h := peel_optLoadBool h
  have hM1 : memEqOutside sA₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
    svm_frame_close
  have pre := stackOnly_of_memEqOutside hM1
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg,
    ix, progId, hparse,
    hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, hcursor_5,
    hcursor_6, hcursor_7, hcursor_8,
    hreq_9⟩, ?_⟩
  svm_symexec h using [commitExitFrame]
  generalize hp : (if livePayout ≤ capLimit then livePayout else capLimit) = payout at h
  obtain ⟨hPL, hPC, hPM⟩ := cappedPayout hp
  have tailAll (hMktOwn : accOwner s mkt = accKey s percProg)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg)
      (hLk : s.linkedCalleeProgs = [])
      (hCore : CoreWithdrawCpiContract (accKey s percProg) s.cpiHandler (poolWithdrawOp k) (poolCashOff k)) :
      debit.effects s sA₆ s' pool receipt mkt (poolCashOff k) payout ∧
        (0 < payout.toNat →
          PoolWithdrawalInvocation s percProg mkt pool (poolWithdrawOp k) (poolTag k) payout) := by
    obtain ⟨hvP, hvR, hvM⟩ := hL.toLiquidityLayout.spans
    have hF : MemStackOr s sA₆ (moduleWrites pool receipt) := by
      unfold moduleWrites
      svm_frame_close
    have ⟨hlo, hhi⟩ : StackRoom sA₆ 793 := (hStA.trans hstack).room_after ⟨hSpLo, hSpHi⟩
    svm_symexec +split h using [peel_accs7_alloc]
    · obtain ⟨⟨⟩, sC, hCpi, h⟩ := (bind_ok_iff ..).mp h
      svm_symexec h
      obtain ⟨⟨allowed, cash, front, status, shares, receiptEq⟩, signed⟩ := signedWithdrawal (by
          simp only [CfgEq] at hstackAlloc_1 hcommitExitQueue hexitCapLimit hCpA
          simp only [hstackAlloc_1, hcommitExitQueue, hsA₅, hsA₄, hsA₃, writeU64_link, hexitCapLimit, hCpA,
            LinkPres.mulDiv _ _ _ _ _ _ hmulDiv, hLk]) hL
        (fun x hx => (hstackAlloc_2 x (fun h => hx (Or.inl h))).trans (hF x hx)) (by omega) (by omega)
        (by
          simp only [CfgEq] at hstackAlloc_1 hcommitExitQueue hexitCapLimit hCpA
          simp only [hstackAlloc_1, hcommitExitQueue, hsA₅, hsA₄, hsA₃, writeU64_cpi, hexitCapLimit, hCpA,
            (mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).2.2.2.2.2.2.2]) hstackAlloc_3 hMktOwn hMktLen hCore hCpi
      have logEq := readsOfMemEq hlog_1
      exact ⟨⟨allowed, ((logEq _).1).trans cash, ((logEq _).1).trans front, ((logEq _).2).trans status,
        ((logEq _).1).trans (shares.trans (stack_frame_readU64 (inAccMem_sub hvP (by decide)) hstackAlloc_2)),
        fun roff ho => ((logEq _).1).trans ((receiptEq roff ho).trans (stack_frame_readU64 (inAccMem_sub hvR ho)
          hstackAlloc_2))⟩, fun _ => signed⟩
    · have zero : payout = 0 := UInt64.le_zero_iff.mp (UInt64.not_lt.mp hc)
      have market := (withdrawLayoutAfterWrites hL hF).2.2.2
      have logEq := readsOfMemEq hlog_1
      exact ⟨⟨zero ▸ Nat.zero_le _, by rw [zero, show debit.update _ 0 = _ from UInt64.sub_zero _, (logEq _).1,
        ← market.readU64 hvM (poolCashOff_fit k)], ((logEq _).1).trans (market.readU64 hvM (by decide)).symm,
        ((logEq _).2).trans (market.readU8 hvM (by decide)).symm, (logEq _).1, fun _ _ => (logEq _).1⟩,
        by simp [zero]⟩
  have liveMul (hMktOwn : accOwner s mkt = accKey s percProg)
      (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
      (hMktMag : s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET)
      (hMktId : s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
        s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))
      (hL : InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg) :
      livePayout.toNat = mulDivNat (s.readU64 (ix.ptr + 1)).toNat
        (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)).toNat
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat := by
    obtain ⟨_, _, hvM⟩ := hL.toLiquidityLayout.spans
    have hvP := hL.toLiquidityLayout.spans.1
    have mh := stackOnly_preserves_hdr pre (WireAuto.CpiBufAuto.inAccMem.mono hL.mktMem (by decide))
    have ph := stackOnly_preserves_hdr pre hL.percMem
    rw [ite_eq_left ⟨⟨⟨mh.owner.trans (hMktOwn.trans ph.key.symm), mh.dataLen ▸ UInt64.le_iff_toNat_le.mpr hMktLen⟩,
      (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).trans hMktMag⟩,
      by rw [stackWord hvM hM1 (by decide), stackWord hvP hM1 (by decide), hMktId]⟩,
      stackWord hvM hM1 (poolCashOff_fit k)] at hmulDiv_2
    exact hmulDiv_2
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
    UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, hcursor, hcursor_1, hcursor_2, hcursor_3,
    hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_4, hreq_6, hreq_7, hreq_9, hreq_11, hreq_13,
    hreq_14, hreq_15, fun hMktOwn hMktLen hMktMag hMktId hL hLk hCore => ?_⟩,
    ⟨⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse, hcursor,
      hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
      fun hMktOwn hMktLen hMktMag hL hLk hCore hD => ?_⟩,
      ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hparse,
        UInt64.le_iff_toNat_le.mp hreq.1, UInt64.le_iff_toNat_le.mp hreq.2, hcursor, hcursor_1, hcursor_2,
        hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_3, hreq_4, hreq_6, hreq_7,
        hreq_9, hreq_11, hreq_13, hreq_14, hreq_15, fun hMktOwn hMktLen hMktMag hMktId hL hLk hCore => ?_⟩⟩⟩
  · obtain ⟨hvP, hvR, _⟩ := hL.toLiquidityLayout.spans
    have hLive := liveMul hMktOwn hMktLen hMktMag hMktId hL
    simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM] at hexitCapLimit_2 hexitCapLimit_3 hCdOk
    have hPI := Nat.le_trans hPL (Nat.le_of_eq hLive)
    have hD5 := hL.poolRecDisj
    have rP : sA₆.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
        s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) := by svm_frame_close
    have rR : sA₆.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
        s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) - s.readU64 (ix.ptr + 1) := by svm_frame_close
    obtain ⟨⟨_, cash, front, status, shares, receiptEq⟩, signed⟩ := tailAll hMktOwn hMktLen hL hLk hCore
    exact ⟨payout, UInt64.lt_iff_toNat_lt.mp hreq_16, UInt64.le_iff_toNat_le.mp hreq_18,
      UInt64.le_iff_toNat_le.mp hreq_17, hmulDiv_1, hCdOk,
      ⟨hPI, fun h0 => (congrArg UInt64.toNat (hPM (hexitCapLimit_2 (UInt64.toNat_inj.mp h0)))).trans hLive,
        fun hd => Nat.le_trans hPC (Nat.le_of_eq (hexitCapLimit_3 hvR hd).2.2.2)⟩,
      withdrawPost hmulDiv_1 (UInt64.le_iff_toNat_le.mp hreq_18) (UInt64.le_iff_toNat_le.mp hreq_17) hPI cash
        (congrArg UInt64.toNat front) (shares.trans rP) (by rw [status]) ((receiptEq _ (by decide)).trans rR) signed⟩
  · obtain ⟨hvP, hvR, _⟩ := hL.toLiquidityLayout.spans
    have hD5 := hL.poolRecDisj
    have k5 (off : UInt64) (h1 : 88 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 128) :
        sA₅.readU64 (AccountView.dataPtr receipt + off) = s.readU64 (AccountView.dataPtr receipt + off) := by
      svm_frame_close
    obtain ⟨⟨_, _, _, _, _, hFin⟩, _⟩ := tailAll hMktOwn hMktLen hL hLk hCore
    simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM, k5, ← hFin] at hexitCapLimit_3 hcommitExitQueue_1
    obtain ⟨_, hLe, -, hCap⟩ := hexitCapLimit_3 hvR hD
    obtain ⟨hP6, hClr, hPart⟩ := hcommitExitQueue_1 hvR hD
    refine ⟨hLe, hP6, fun he => hClr (by simp [he]), fun hne => ?_⟩
    obtain ⟨a, b, c⟩ := hPart fun h0 => hne (by simpa using UInt64.sub_eq_iff_eq_add.mp h0)
    exact ⟨a, b, by rw [c, u64_sub_toNat_noWrap (Nat.le_trans (Nat.le_of_eq hCap) (Nat.div_le_of_le_mul
      (Nat.mul_le_mul_right _ hLe))), hCap]⟩
  · obtain ⟨hvP, hvR, _⟩ := hL.toLiquidityLayout.spans
    have hLive := liveMul hMktOwn hMktLen hMktMag hMktId hL
    simp (disch := decide) only [stackWord hvP hM, stackWord hvR hM] at hexitCapLimit_2 hexitCapLimit_3
    obtain ⟨⟨hPayLe, hCash, _, _, _, _⟩, hInv⟩ := tailAll hMktOwn hMktLen hL hLk hCore
    have hCashNat :
        (s'.readU64 (AccountView.dataPtr mkt + poolCashOff k)).toNat =
          (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)).toNat - payout.toNat := by
      rw [hCash]
      simpa [debit] using (u64_sub_toNat_noWrap hPayLe)
    refine ⟨payout, ?_⟩
    dsimp
    by_cases hd : (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat = 0
    · have hpz : payout.toNat = mulDivNat (s.readU64 (ix.ptr + 1)).toNat
          (s.readU64 (AccountView.dataPtr mkt + poolCashOff k)).toNat
          (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat :=
        (congrArg UInt64.toNat (hPM (hexitCapLimit_2 (UInt64.toNat_inj.mp hd)))).trans hLive
      refine ⟨by simp [hd, hpz], hPayLe, hCashNat, hInv⟩
    · have hPos : 0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat :=
        Nat.pos_of_ne_zero hd
      have hCapEq : capLimit.toNat = mulDivNat (s.readU64 (ix.ptr + 1)).toNat
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
          (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat := by
        simpa [MathSpecs.floorMulDiv_eq_mulDivNat] using (hexitCapLimit_3 hvR hPos).2.2.2
      have hMin : payout.toNat = min livePayout.toNat capLimit.toNat := by
        subst hp
        split
        · rename_i hle
          exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp hle)).symm
        · rename_i hle
          have := mt UInt64.le_iff_toNat_le.mpr hle
          exact (Nat.min_eq_right (by omega)).symm
      refine ⟨?_, hPayLe, hCashNat, hInv⟩
      rw [hMin, hLive, hCapEq]
      simp [hd, mulDivNat]
section
variable {input : Ptr} {k : UInt8} {s s' : SvmState} (hSpLo : 888 < s.stackSp.toNat)
  (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hK : peekPoolKind input s = .ok k s)
  (h : InsuranceModule.handleWithdraw input s = .ok () s')
include hSpLo hSpHi hK h
theorem compiled_insWithdraw_refines_gen : type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.1
theorem compiled_withdraw_timer_gate : type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).1
theorem compiled_withdraw_consumes_pending :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.1) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.1
theorem compiled_withdraw_exact_payout :
    type_of% ((withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.2) :=
  (withdrawalRun rfl rfl rfl rfl hSpLo hSpHi hK h).2.2.2.2
end

private theorem mulDivNat_pos_of_mul_ge {a b d : Nat} (hd : 0 < d) (hMul : d ≤ a * b) :
    0 < mulDivNat a b d := by
  simpa [mulDivNat] using Nat.div_pos hMul hd

private theorem min_nat_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    0 < min a b := by
  exact Nat.succ_le_iff.mp ((Nat.le_min).2 ⟨Nat.succ_le_of_lt ha, Nat.succ_le_of_lt hb⟩)

-- Conditional marketId binding for `handleWithdraw` is proven at `compiled_withdraw_live_binds_marketId` below.
theorem withdraw_exact_payout_nonzero {burn dly xCap pend I S payout : Nat}
    (hEq : payout = if dly = 0 then mulDivNat burn I S else min (mulDivNat burn I S) (mulDivNat burn xCap pend))
    (hS : 0 < S) (hLive : S ≤ burn * I) (hPend : 0 < dly → 0 < pend)
    (hCap : 0 < dly → pend ≤ burn * xCap) : 0 < payout := by
  rw [hEq]
  by_cases hd : dly = 0
  · simp [hd]
    exact mulDivNat_pos_of_mul_ge hS hLive
  · have hPos : 0 < dly := Nat.pos_of_ne_zero hd
    have hLivePos : 0 < mulDivNat burn I S := mulDivNat_pos_of_mul_ge hS hLive
    have hCapPos : 0 < mulDivNat burn xCap pend := by
      exact mulDivNat_pos_of_mul_ge (hPend hPos) (hCap hPos)
    simp [hd, min_nat_pos hLivePos hCapPos]

theorem compiled_insWithdraw_refines_insPoolStep {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    type_of% ((withdrawalRun (contract := CoreInsWithdrawCpiContract) poolCashOff_zero.symm
      poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1) :=
  (withdrawalRun poolCashOff_zero.symm poolWithdrawOp_zero.symm poolTag_zero.symm rfl hSpLo hSpHi hK h).2.2.1
theorem compiled_buffer_pool_withdraw_cpi_op25 {input : Ptr} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 1 s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    (type_of% ((withdrawalRun (contract := fun pid cpi => CoreWithdrawCpiContract pid cpi IxOp.withdrawBuffer
      MktOff.buffer) poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1)) ∧
      TAG_BUF_POOL ≠ TAG_INS_POOL ∧ (type_of% (compiled_withdraw_timer_gate hSpLo hSpHi hK h)) :=
  ⟨(withdrawalRun poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hSpLo hSpHi hK h).2.2.1,
    by decide, compiled_withdraw_timer_gate hSpLo hSpHi hK h⟩
private theorem requestNavOfRun {c : Bool} {mData : Ptr} {f : UInt64 → SolanaM Unit} {s s' : SvmState}
    (h : (if c = true then requestNav 0 mData >>= f else pure 0 >>= f) s = .ok () s') :
    ∃ nav : UInt64, (nav.toNat = 0 ∨ nav.toNat = (s.readU64 (mData + MktOff.insurance)).toNat +
      (s.readU64 (mData + MktOff.insFronted)).toNat) ∧ f nav s = .ok () s' := by
  cases c
  · exact ⟨0, Or.inl rfl, h⟩
  · simp only [ite_true, requestNav, beq_self_eq_true, bind_assoc] at h
    svm_symexec h
    refine ⟨_, Or.inr (u64_add_toNat_noWrap hadd), ?_⟩
    exact h
theorem compiled_requestWithdraw_locks_timer {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧ 9 ≤ ix.len.toNat ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧ 0 < (s.readU64 (ix.ptr + 1)).toNat ∧
      (s.readU64 (ix.ptr + 1)).toNat ≤ (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat ∧
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       inAccMem (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) 8 →
       spansDisjoint (AccountView.dataPtr receipt) InsRecOff.size
         (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = s.slot ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot)).toNat =
         s.slot.toNat + (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat ∧
       (∃ nav : UInt64, nav.toNat ≤ (s.readU64 (AccountView.dataPtr mkt + MktOff.insurance)).toNat +
          (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat ∧
         (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat = MathSpecs.floorMulDiv
           (s.readU64 (ix.ptr + 1)).toNat nav.toNat
           (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
  unfold InsuranceModule.handleRequestWithdrawK at h
  svm_symexec h using [checkInsPool]
  obtain ⟨nav, hNav, h⟩ := requestNavOfRun h
  have hRoom : MathSpecs.StackRoom s 8 := ⟨by omega, hSpHi⟩
  svm_symexec h using [ins_clock]
  refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, UInt64.le_iff_toNat_le.mp hreq, hreq_2, hreq_10, hreq_9,
    hreq_13, UInt64.lt_iff_toNat_lt.mp hreq_11, UInt64.le_iff_toNat_le.mp hreq_15, hreq_16,
    UInt64.lt_iff_toNat_lt.mp hreq_12, fun (_ : SpanValid _ InsRecOff.size) (_ : SpanValid _ 8) _ _ => ?_⟩
  rw [hF₁.slotEq] at hs₄ hs₅ hadd
  exact ⟨by svm_frame_close, by svm_frame_close, (congrArg UInt64.toNat (by svm_frame_close)).trans
    (u64_add_toNat_noWrap hadd), ⟨nav, by omega, (congrArg UInt64.toNat (by svm_frame_close)).trans hmulDiv_2⟩,
    by svm_frame_close, by svm_frame_close⟩
theorem compiled_requestWithdraw_requires_delay {input : Ptr} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok 0 s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat :=
  let ⟨pool, receipt, owner, mkt, ix, progId, hP4, _, _, _, _, _, _, _, _, hDelay, _⟩ :=
    compiled_requestWithdraw_locks_timer hSpLo hSpHi hK h
  ⟨pool, receipt, owner, mkt, ix, progId, hP4, hDelay⟩
theorem compiled_cancelWithdraw_resets_start_slot {input : Ptr} {s s' : SvmState}
    (hSpLo : 40 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleCancelWithdraw input s = .ok () s') :
    ∃ (receipt owner : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict2 input PErr.aliasedAccounts s = .ok (receipt, owner, ix, progId) s ∧
      s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawRequestSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0 ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.startSlot) = s.slot ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)) := by
  unfold InsuranceModule.handleCancelWithdraw at h
  svm_symexec h using [ins_clock]
  exact ⟨receipt, owner, _, progId, hparse, hreq_1, hreq_5, fun (_ : SpanValid _ InsRecOff.size) => by svm_pres_close⟩

/-! ### Reincarnation guard and market transitions -/
theorem compiled_deposit_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ AccountView.nextCursor pool s = .ok receipt s ∧
      AccountView.nextCursor receipt s = .ok owner s ∧ AccountView.nextCursor owner s = .ok dex s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ accKey s mkt = readPubkey s (pool.dataPtr + InsPoolOff.market) ∧
      s.readU32 (mkt.dataPtr + MktOff.magic) = MAGIC_MARKET ∧
      s.readU64 (pool.dataPtr + InsPoolOff.marketId) = s.readU64 (mkt.dataPtr + MktOff.marketId) := by
  replace h := runOfPoolKind (g := handleDepositK) hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := peel_optLoad h
  svm_symexec h using [requireMarketId]
  exact ⟨n, pool, receipt, owner, dex, mkt, ix, progId, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3,
    hreq_14, hreq_18, hreq_19⟩
theorem compiled_requestWithdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) ≠ 0 →
       accOwner s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU64 (mkt.dataPtr + MktOff.marketId) = s.readU64 (pool.dataPtr + InsPoolOff.marketId)) := by
  replace h := runOfPoolKind (g := handleRequestWithdrawK) hK h
  unfold InsuranceModule.handleRequestWithdrawK at h
  svm_symexec h using [checkInsPool]
  refine ⟨pool, receipt, owner, mkt, ix, progId, hparse, hreq_13, fun hvR hNz => ?_⟩
  by_cases hc : (decide (readPubkey s mkt.ownerPtr = readPubkey s (pool.dataPtr + InsPoolOff.percolatorProg)) &&
      decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) && (s.readU32 (mkt.dataPtr + MktOff.magic) ==
      MAGIC_MARKET) && (s.readU64 (mkt.dataPtr + MktOff.marketId) == s.readU64 (pool.dataPtr + InsPoolOff.marketId))) =
      true
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    exact ⟨hc.1.1.1, UInt64.le_iff_toNat_le.mp hc.1.1.2, hc.1.2, hc.2⟩
  · rw [ite_eq_right hc, pure_bind] at h
    have hRoom : MathSpecs.StackRoom s 8 := ⟨by omega, hSpHi⟩
    svm_symexec h using [ins_clock]
    have hC0 : capPayout = 0 := UInt64.toNat_inj.mp (hmulDiv_2.trans (by simp))
    exact absurd ((show s'.readU64 (receipt.dataPtr + InsRecOff.exitCapPayout) = capPayout from by
      have _ : SpanValid receipt.dataPtr InsRecOff.size := hvR
      svm_frame_close).trans hC0) hNz
theorem insPoolTrace_res_implies_f_zero {maxFrontBps I0 F0 S0 IN FN SN : Nat} {r0 rN : Bool}
    (hTr : InsPoolTrace maxFrontBps (I0, F0, S0, r0) (IN, FN, SN, rN)) (hPre : r0 = true → F0 = 0)
    (hRes : rN = true) : FN = 0 := by
  suffices ∀ st, InsPoolTrace maxFrontBps (I0, F0, S0, r0) st → st.2.2.2 = true → st.2.1 = 0 from this _ hTr hRes
  intro st hT
  induction hT with
  | refl => exact hPre
  | snoc _ hStep ih => cases hStep with
    | fronting => exact nofun
    | repay => exact fun hR => Nat.sub_eq_zero_of_le (Nat.le_trans (Nat.le_of_eq (ih hR)) (by omega))
    | resolveSweep => exact fun _ => rfl
    | _ => exact ih
def acctMagic (a : ChainAcct) : UInt32 := byteArrayReadU32 a.data 0
def isLiveMktAcct (progId : Pubkey) (a : ChainAcct) : Prop :=
  a.owner = progId ∧ a.data.size = MktOff.size.toNat ∧ acctMagic a = MAGIC_MARKET
def acctMktStatus (a : ChainAcct) : UInt8 := byteArrayRead a.data MktOff.status.toNat
def acctMktMaxFrontBps (a : ChainAcct) : UInt16 := byteArrayReadU16 a.data MktOff.maxFrontBps.toNat
def acctMktInsurance (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insurance.toNat
def acctMktInsFronted (a : ChainAcct) : UInt64 := byteArrayReadU64 a.data MktOff.insFronted.toNat
def acctMktInsuranceAuth (a : ChainAcct) : Pubkey := byteArrayReadPubkey a.data MktOff.insuranceAuth.toNat
def MktInsStepLaw (progId : Pubkey) (signers : List Pubkey) (a1 a2 : ChainAcct) : Prop :=
  isLiveMktAcct progId a1 → isLiveMktAcct progId a2 →
    let I1 := (acctMktInsurance a1).toNat
    let F1 := (acctMktInsFronted a1).toNat
    let I2 := (acctMktInsurance a2).toNat
    let F2 := (acctMktInsFronted a2).toNat
    (acctMktStatus a1 = STATUS_RESOLVED → acctMktStatus a2 = STATUS_RESOLVED) ∧
    (acctMktStatus a2 = STATUS_RESOLVED → (acctMktStatus a1 ≠ STATUS_RESOLVED ∨ F1 = 0) → F2 = 0) ∧
    ((acctMktInsuranceAuth a1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth a1 ∈ signers ∧ F2 = F1 ∧ I2 ≤ I1) ∨
     ((acctMktStatus a2 ≠ STATUS_RESOLVED → I1 + F1 ≤ I2 + F2 ∧ ((I1 ≤ I2 ∧ F2 ≤ F1) ∨
          (I2 + F2 = I1 + F1 ∧ F2 * BPS_DEN.toNat ≤ (I2 + F2) * (acctMktMaxFrontBps a1).toNat))) ∧
      (acctMktStatus a2 = STATUS_RESOLVED → acctMktInsuranceAuth a1 ≠ Pubkey.zero → I1 ≤ I2)))
private theorem singleTo {m : Nat} {a b : Nat × Nat × Nat × Bool} (b' : Nat × Nat × Nat × Bool)
    (h : InsPoolStep m a b) (e : b = b') : InsPoolTrace m a b' := e ▸ .single h
private theorem donateTo {m I F S I' : Nat} {r : Bool} (h : I ≤ I') : InsPoolTrace m (I, F, S, r) (I', F, S, r) :=
  singleTo _ (.donate I F S (I' - I) r) (by rw [Nat.add_sub_cancel' h])
private theorem repayTo {m I F S F' : Nat} {r : Bool} (hF : F' ≤ F) :
    InsPoolTrace m (I, F, S, r) (I + (F - F'), F', S, r) :=
  singleTo _ (.repay I F S (F - F') r (Nat.sub_le F F')) (by rw [Nat.sub_sub_self hF])
private theorem frontTo {m I F S I' F' : Nat} (hI : I' ≤ I) (hSum : I' + F' = I + F)
    (hCap : F' * BPS_DEN.toNat ≤ (I' + F') * m) : InsPoolTrace m (I, F, S, false) (I', F', S, false) :=
  have hF : F + (I - I') = F' := by omega
  singleTo _ (.fronting I F S (I - I') (Nat.sub_le I I') (hF.symm ▸ hSum ▸ hCap)) (by rw [Nat.sub_sub_self hI, hF])
theorem core_mktInsStepLaw_refines_insPoolTrace
    {percProgId : Pubkey} {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat}
    (hLaw : MktInsStepLaw percProgId signers m1 m2) (hL1 : isLiveMktAcct percProgId m1)
    (hL2 : isLiveMktAcct percProgId m2) (hAuthNZ : acctMktInsuranceAuth m1 ≠ Pubkey.zero)
    (hNoSig : acctMktInsuranceAuth m1 ∉ signers)
    (hPreResF : acctMktStatus m1 = STATUS_RESOLVED → (acctMktInsFronted m1).toNat = 0) :
    InsPoolTrace (acctMktMaxFrontBps m1).toNat
      ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
      ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED)) := by
  obtain ⟨hResMono, hB, hC⟩ := hLaw hL1 hL2
  rcases hC with ⟨_, hSig, _, _⟩ | ⟨hNonRes, hRes⟩
  · exact absurd hSig hNoSig
  by_cases hSt2 : acctMktStatus m2 = STATUS_RESOLVED
  · rw [decide_eq_true hSt2, hB hSt2 ((Decidable.em _).symm.imp_right hPreResF)]
    exact .trans (.single (.resolveSweep _ _ _ _)) (donateTo (hRes hSt2 hAuthNZ))
  have hSt1 : acctMktStatus m1 ≠ STATUS_RESOLVED := fun h1 => hSt2 (hResMono h1)
  rw [decide_eq_false hSt1, decide_eq_false hSt2]
  rcases hNonRes hSt2 with ⟨hSumLe, ⟨hILe, hFLe⟩ | ⟨hSumEq, hCap⟩⟩
  · exact .trans (repayTo hFLe) (donateTo (by omega))
  by_cases hI2Le : (acctMktInsurance m2).toNat ≤ (acctMktInsurance m1).toNat
  · exact frontTo hI2Le hSumEq hCap
  · exact .trans (repayTo (by omega)) (donateTo (by omega))
private abbrev poolState (s : SvmState) (market pool : AccountView) :=
  ((s.readU64 (market.dataPtr + MktOff.insurance)).toNat, (s.readU64 (market.dataPtr + MktOff.insFronted)).toNat,
    (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat, decide (s.readU8 (market.dataPtr + MktOff.status) =
    STATUS_RESOLVED))
inductive CombinedInsStep (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop
  | modDeposit {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 672 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleDeposit input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (init : 0 < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsDepositCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps (poolState s a.market a.pool) (poolState s' a.market a.pool)
  | modWithdraw {input : Ptr} {s s' : SvmState} {a : InsLiquidityAccounts} (room : 888 < s.stackSp.toNat)
      (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (kind : peekPoolKind input s = .ok 0 s)
      (run : handleWithdraw input s = .ok () s') (parse : a.Parsed input s) (pool : accKey s a.pool = poolKey)
      (core : accKey s a.core = percProgId) (own : accOwner s a.market = percProgId)
      (len : MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat)
      (magic : s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET)
      (mktId : s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId))
      (burn : (s.readU64 (a.ix.ptr + 1)).toNat < (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat)
      (layout : InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram
        a.core) (link : s.linkedCalleeProgs = []) (contract : CoreInsWithdrawCpiContract percProgId s.cpiHandler) :
      CombinedInsStep percProgId poolKey maxFrontBps (poolState s a.market a.pool) (poolState s' a.market a.pool)
  | coreMktStep {signers : List Pubkey} {m1 m2 : ChainAcct} {S : Nat} (hLaw : MktInsStepLaw percProgId signers m1 m2)
      (hL1 : isLiveMktAcct percProgId m1) (hL2 : isLiveMktAcct percProgId m2)
      (hAuthEq : acctMktInsuranceAuth m1 = poolKey) (hPoolNZ : poolKey ≠ Pubkey.zero) (hNoSig : poolKey ∉ signers)
      (hMaxBps : (acctMktMaxFrontBps m1).toNat = maxFrontBps) :
      CombinedInsStep percProgId poolKey maxFrontBps
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, S, decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, S, decide (acctMktStatus m2 = STATUS_RESOLVED))
abbrev CombinedInsTrace (percProgId poolKey : Pubkey) (maxFrontBps : Nat) :
    (Nat × Nat × Nat × Bool) → (Nat × Nat × Nat × Bool) → Prop := Star (CombinedInsStep percProgId poolKey maxFrontBps)
theorem combinedInsStep_refines_insPoolTrace {percProgId poolKey : Pubkey} {maxFrontBps : Nat}
    {st1 st2 : Nat × Nat × Nat × Bool} (hStep : CombinedInsStep percProgId poolKey maxFrontBps st1 st2)
    (hPreResF : st1.2.2.2 = true → st1.2.1 = 0) : InsPoolTrace maxFrontBps st1 st2 := by
  cases hStep with
  | @modDeposit input s post a room hi kind run parse _ core init layout link contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, ref⟩ := compiled_insDeposit_refines_insPoolStep room hi kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hM⟩ := ref layout link contract
    exact .single ((hM.resolve_left fun h => absurd h.1 (Nat.ne_of_gt init)).2.2.2.2.2.1 maxFrontBps)
  | @modWithdraw input s post a room hi kind run parse _ core own len magic mktId burn layout link contract =>
    obtain ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid, hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      _, _, _, _, _, _, _, _, _, ref⟩ := compiled_insWithdraw_refines_insPoolStep room hi kind run
    cases parse.unique (a := a) (b := ⟨n, pool, r, o, d, m, t, q, v, tp, c, ix, pid⟩)
      ⟨hp, hn, hl, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    subst core
    obtain ⟨_, facts⟩ := ref own len magic mktId layout link contract
    exact .single ((facts.2.2.2.2.2.2.2.2.2.2.2.2.2 burn).1 maxFrontBps)
  | coreMktStep hLaw hL1 hL2 hAuthEq hPoolNZ hNoSig hMaxBps =>
    subst hAuthEq hMaxBps
    exact core_mktInsStepLaw_refines_insPoolTrace hLaw hL1 hL2 hPoolNZ hNoSig
      (fun hSt1 => hPreResF (decide_eq_true hSt1))
theorem combinedInsTrace_refines_insPoolTrace
    {percProgId poolKey : Pubkey} {maxFrontBps : Nat} {st0 stN : Nat × Nat × Nat × Bool}
    (hTr : CombinedInsTrace percProgId poolKey maxFrontBps st0 stN)
    (hPreResF : st0.2.2.2 = true → st0.2.1 = 0) : InsPoolTrace maxFrontBps st0 stN := by
  induction hTr with
  | refl => exact Star.refl _
  | @snoc _ _ _ hSt ih =>
    exact InsPoolTrace.trans ih
      (combinedInsStep_refines_insPoolTrace hSt (fun hR => insPoolTrace_res_implies_f_zero ih hPreResF hR))

/-! ### Issue #98 companion fixes (Items 4, 5b, 6) -/
/-- Issue #98 Item 5b: `InsuranceModule.handleDeposit` requires `ix.len = 9 ∨ 17 ≤ ix.len.toNat`. -/
theorem insuranceModule_deposit_enforces_ix_len {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleDeposit input s = .ok () s') :
    ∃ (n : UInt64) (pool : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧ (ix.len = 9 ∨ 17 ≤ ix.len.toNat) := by
  replace h := runOfPoolKind (g := handleDepositK) hK h
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  exact ⟨n, pool, ix, progId, hparse, hreq.2.elim Or.inl (fun h17 => Or.inr (UInt64.le_iff_toNat_le.mp h17))⟩

private theorem bind_ok_left {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s₁ : SvmState} {a : α}
    (h : m s = .ok a s₁) : (m >>= f) s = f a s₁ := by
  simp only [Bind.bind, SolanaM.bind, h]

private theorem bind_err_left {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s' : SvmState} {e : UInt64}
    (h : m s = .err e s') : (m >>= f) s = .err e s' := by
  simp only [Bind.bind, SolanaM.bind, h]

/-- Issue #98 Item 5b (rejection): `handleDepositK` rejects truncated `10 ≤ ix.len < 17` payloads. -/
theorem insuranceModule_depositK_rejects_truncated_minShares {kind : UInt8} {input : Ptr} {s : SvmState}
    {n : UInt64} {pool : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : parseIxOnly input s = .ok (n, pool, ix, progId) s)
    (hTrunc : 10 ≤ ix.len.toNat ∧ ix.len.toNat < 17) :
    InsuranceModule.handleDepositK kind input s = .err Err.invalidInstructionData s := by
  have hCond : (n >= 10 && (ix.len == 9 || ix.len >= 17)) = false := by
    simp only [Bool.and_eq_false_imp, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    intro _
    refine ⟨fun h9 => ?_, fun h17 => ?_⟩
    · have : ix.len.toNat = 9 := congrArg UInt64.toNat h9
      omega
    · have hLe := UInt64.le_iff_toNat_le.mp h17
      have h17n : (17 : UInt64).toNat = 17 := rfl
      omega
  have hReq : SolanaM.require (n >= 10 && (ix.len == 9 || ix.len >= 17)) Err.invalidInstructionData s =
      .err Err.invalidInstructionData s := by
    simp only [SolanaM.require, hCond, Bool.false_eq_true, ↓reduceIte, SolanaM.fail]
  unfold InsuranceModule.handleDepositK
  rw [bind_ok_left hp]
  dsimp only
  exact bind_err_left hReq

/-- Issue #98 Item 6: `InitPool` enforces `2_060_160 ≤ rentLamports` (`(128 + InsPoolOff.size) * 6_960`). -/
theorem insuranceModule_initPool_enforces_rent_floor_168 {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleInitPool input s = .ok () s') :
    ∃ (pool payer mkt dex mint perc sys : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict7 input PErr.aliasedAccounts s = .ok (pool, payer, mkt, dex, mint, perc, sys, ix, progId) s ∧
      2_060_160 ≤ (s.readU64 (ix.ptr + 10)).toNat ∧
      (128 + InsPoolOff.size.toNat) * 6_960 ≤ (s.readU64 (ix.ptr + 10)).toNat := by
  unfold InsuranceModule.handleInitPool at h
  svm_symexec h
  replace h := peel_optLoadU8 (peel_optLoad h)
  svm_symexec h
  have hRent : 2_060_160 ≤ (s.readU64 (ix.ptr + 10)).toNat :=
    UInt64.le_iff_toNat_le.mp hreq_8
  have hBytes : (128 + InsPoolOff.size.toNat) * 6_960 = 2_060_160 := by decide
  refine ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, ix, progId, hparse, hRent, ?_⟩
  rw [hBytes]
  exact hRent

private theorem cpiTrace_wdTailZero (rData pData : Ptr) (burnShares newRecSh newTotSh delay capLimit ins : UInt64) :
    PreservesCpiTrace (do
      storeU64 rData InsRecOff.shares newRecSh
      let oldMin ← loadU64 rData InsRecOff.minShares
      let newMin := if newRecSh == 0 then 0 else if oldMin <= newRecSh then oldMin else newRecSh
      storeU64 rData InsRecOff.minShares newMin
      storeU64 pData InsPoolOff.totalShares newTotSh
      commitExitQueue rData delay burnShares capLimit
      log64 EVT_INS_WITHDRAW burnShares 0 newTotSh ins) := by
  refine PreservesCpiTrace.bind (PreservesCpiTrace.storeU64 _ _ _) fun _ =>
    PreservesCpiTrace.bind (PreservesCpiTrace.of_pureM (PureM.loadU64 _ _)) fun _ =>
    PreservesCpiTrace.bind (PreservesCpiTrace.storeU64 _ _ _) fun _ =>
    PreservesCpiTrace.bind (PreservesCpiTrace.storeU64 _ _ _) fun _ =>
    PreservesCpiTrace.bind ?_ fun _ => cpiTrace_log64 _ _ _ _ _
  unfold commitExitQueue
  exact PreservesCpiTrace.ite _ (fun _ =>
    PreservesCpiTrace.bind (PreservesCpiTrace.of_pureM (PureM.loadU64 _ _)) fun _ =>
    PreservesCpiTrace.bind (PreservesCpiTrace.storeU64 _ _ _) fun _ =>
    PreservesCpiTrace.cond _
      (fun _ => PreservesCpiTrace.bind (PreservesCpiTrace.storeU64 _ _ _) fun _ =>
        PreservesCpiTrace.bind (PreservesCpiTrace.storeU64 _ _ _) fun _ => PreservesCpiTrace.storeU64 _ _ _)
      (fun _ => PreservesCpiTrace.bind (PreservesCpiTrace.of_pureM (PureM.loadU64 _ _)) fun _ =>
        PreservesCpiTrace.storeU64 _ _ _)) fun _ => PreservesCpiTrace.pure ()

private theorem mulDiv64_zero_ok {a c r : UInt64} {s t : SvmState}
    (h : Math.mulDiv64 a 0 c s = .ok r t) : r = 0 ∧ t = s := by
  have hSt : t = s := MathSpecs.mulDiv64_fast_preserves_state _ 0 _ r s t (Or.inr (Or.inl rfl)) h
  unfold Math.mulDiv64 at h
  obtain ⟨⟨⟩, _, _, h⟩ := (bind_ok_iff ..).mp h
  simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte, pure_ok_iff] at h
  exact ⟨h.1, hSt⟩

private theorem withdrawK_zeroIns_tail {s sM s' : SvmState}
    {rData pData : Ptr} {burnShares curSh totSh delay capLimit : UInt64}
    (hSpM : sM.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hTrM : sM.cpiTrace = s.cpiTrace)
    (hT : (do
      let newRecSh := curSh - burnShares
      let newTotSh := totSh - burnShares
      storeU64 rData InsRecOff.shares newRecSh
      let oldMin ← loadU64 rData InsRecOff.minShares
      let newMin := if newRecSh == 0 then 0 else if oldMin <= newRecSh then oldMin else newRecSh
      storeU64 rData InsRecOff.minShares newMin
      storeU64 pData InsPoolOff.totalShares newTotSh
      commitExitQueue rData delay burnShares capLimit
      log64 EVT_INS_WITHDRAW burnShares 0 newTotSh 0) sM = .ok () s') :
    s'.cpiTrace = s.cpiTrace ∧
    (∀ (pool receipt : AccountView), rData = receipt.dataPtr → pData = pool.dataPtr →
      inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
      spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr receipt) InsRecOff.size →
      s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) = curSh - burnShares ∧
      s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) = totSh - burnShares) := by
  refine ⟨(cpiTrace_wdTailZero _ _ _ _ _ _ _ _ _ _ _ hT).trans hTrM,
    fun pool receipt hEqR hEqP hPM hRM hDisj => ?_⟩
  subst hEqR hEqP
  have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
  have hvR : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := inAccMem_sub hRM (by decide)
  have hDp : spansDisjoint (AccountView.dataPtr pool + InsPoolOff.totalShares) 8
      (AccountView.dataPtr receipt) InsRecOff.size := spansDisjoint_sub_left hvP (by decide) hDisj
  have hDr : spansDisjoint (AccountView.dataPtr receipt + InsRecOff.shares) 8
      (AccountView.dataPtr pool) InsPoolOff.size :=
    spansDisjoint_sub_left hvR (by decide) (spansDisjoint_symm hDisj)
  svm_symexec hT using [commitExitFrame]
  exact ⟨by svm_frame_close, by svm_frame_close⟩

/-- Issue #98 Item 4 (no cross-marketId payout): if `handleWithdrawK` executes a Core CPI (`s'.cpiTrace ≠ s.cpiTrace`),
    then `mkt` is live (`percProg`-owned, `≥ MktOff.size`, `MAGIC_MARKET`) AND `mkt.marketId = pool.marketId`. -/
theorem insuranceModule_withdrawK_payout_requires_live_matching_marketId {kind : UInt8} {input : Ptr}
    {s s' : SvmState} (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdrawK kind input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem mkt (88 + MktOff.size.toNat) →
       inAccMem percProg 88 → s'.cpiTrace ≠ s.cpiTrace →
       accOwner s mkt = accKey s percProg ∧
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)) := by
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := withdrawMinRead h
  svm_symexec h
  obtain ⟨sA, hFA, hStA, _, hCt, _, h⟩ := withdrawCooldown (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [exitCapOfRun]
  have hM1 : memEqOutside sA₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  have pre := stackOnly_of_memEqOutside hM1
  svm_symexec h
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8, hreq_9,
    fun hPM hMM hCM hCpiNe => ?_⟩
  by_cases hc :
      (decide (readPubkey sA₁ (AccountView.ownerPtr mkt) = readPubkey sA₁ (AccountView.keyPtr percProg)) &&
       decide (sA₁.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
       (sA₁.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET) &&
       (sA₁.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
         sA₁.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))) = true
  · have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
    have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hMM (by decide)
    have mh := stackOnly_preserves_hdr pre (WireAuto.CpiBufAuto.inAccMem.mono hMM (by decide))
    have ph := stackOnly_preserves_hdr pre hCM
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rw [stackWord hvM hM1 (by decide), stackWord hvP hM1 (by decide)] at hc
    refine ⟨mh.owner.symm.trans (hc.1.1.1.trans ph.key), UInt64.le_iff_toNat_le.mp (mh.dataLen ▸ hc.1.1.2),
      (stack_frame_readU32 (inAccMem_sub hvM (by decide)) hM1).symm.trans hc.1.2, hc.2⟩
  · rw [ite_eq_right hc] at h
    simp only [pure_bind] at h
    obtain ⟨livePayout, sM, hM, hT⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := mulDiv64_zero_ok hM
    rw [ite_eq_left (show (0 : UInt64) ≤ capLimit from UInt64.zero_le)] at hT
    simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte] at hT
    replace hT := ((do_require_bind_ok ..).mp hT).2
    exact absurd (withdrawK_zeroIns_tail (Nat.le_trans hstack.2 (Nat.le_trans hStA.2 hSpHi))
      (hexitCapLimit_1.trans hCt) hT).1 hCpiNe

/-- Conditional `marketId` binding for `handleWithdraw`: binds `mkt` to `pool.market` unconditionally, and whenever
    `handleWithdraw` emits a Core CPI (`s'.cpiTrace ≠ s.cpiTrace`), `mkt` is live and `mkt.marketId = pool.marketId`. -/
theorem compiled_withdraw_live_binds_marketId {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleWithdraw input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem mkt (88 + MktOff.size.toNat) →
       inAccMem percProg 88 → s'.cpiTrace ≠ s.cpiTrace →
       accOwner s mkt = accKey s percProg ∧
       MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat ∧
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET ∧
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId)) :=
  insuranceModule_withdrawK_payout_requires_live_matching_marketId hSpLo hSpHi (runOfPoolKind hK h)

/-- Issue #98 Item 4 (zero-cash retirement on mismatched `marketId`): if `mkt.marketId ≠ pool.marketId`
    (e.g. a closed market pubkey reused by a new live market), `handleWithdrawK` treats `ins = 0`,
    sets `payout = 0`, emits ZERO Core CPI (`s'.cpiTrace = s.cpiTrace`), and still burns `burnShares` from
    both the receipt and the pool so LPs can close receipts and reclaim rent. -/
theorem insuranceModule_withdrawK_mismatched_marketId_zero_payout_no_cpi {kind : UInt8} {input : Ptr}
    {s s' : SvmState} (hSpLo : 888 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : InsuranceModule.handleWithdrawK kind input s = .ok () s') :
    ∃ (n : UInt64) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
      (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseIxOnly input s = .ok (n, pool, ix, progId) s ∧
      AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
      AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
      AccountView.nextCursor mkt s = .ok destTok s ∧ AccountView.nextCursor destTok s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
      AccountView.nextCursor tokProg s = .ok percProg s ∧
      (inAccMem pool (88 + InsPoolOff.size.toNat) → inAccMem receipt (88 + InsRecOff.size.toNat) →
       inAccMem mkt (88 + MktOff.size.toNat) →
       spansDisjoint (AccountView.dataPtr pool) InsPoolOff.size (AccountView.dataPtr receipt) InsRecOff.size →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ≠
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       s'.cpiTrace = s.cpiTrace ∧
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
         s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
       s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1)) := by
  unfold InsuranceModule.handleWithdrawK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  replace h := withdrawMinRead h
  svm_symexec h
  obtain ⟨sA, hFA, hStA, _, hCt, _, h⟩ := withdrawCooldown (Nat.le_trans (by decide) (Nat.le_of_lt hSpLo)) h
  svm_symexec h using [exitCapOfRun]
  have hM1 : memEqOutside sA₁.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by svm_frame_close
  svm_symexec h
  refine ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8,
    fun hPM hRM hMM hDisj hIdNe => ?_⟩
  have hvP : SpanValid (AccountView.dataPtr pool) InsPoolOff.size := inAccMem_sub hPM (by decide)
  have hvM : SpanValid (AccountView.dataPtr mkt) MktOff.size := inAccMem_sub hMM (by decide)
  have hc : (decide (readPubkey sA₁ (AccountView.ownerPtr mkt) = readPubkey sA₁ (AccountView.keyPtr percProg)) &&
       decide (sA₁.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size) &&
       (sA₁.readU32 (AccountView.dataPtr mkt + MktOff.magic) == MAGIC_MARKET) &&
       (sA₁.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ==
         sA₁.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId))) = false := by
    simp only [Bool.and_eq_false_imp, beq_eq_false_iff_ne]
    intro _
    rw [stackWord hvM hM1 (by decide), stackWord hvP hM1 (by decide)]
    exact hIdNe
  rw [ite_eq_right (Bool.eq_false_iff.mp hc)] at h
  simp only [pure_bind] at h
  obtain ⟨livePayout, sM, hM, hT⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, rfl⟩ := mulDiv64_zero_ok hM
  rw [ite_eq_left (show (0 : UInt64) ≤ capLimit from UInt64.zero_le)] at hT
  simp only [show ¬ ((0 : UInt64) > 0) by decide, ↓reduceIte] at hT
  replace hT := ((do_require_bind_ok ..).mp hT).2
  obtain ⟨hTr, hBurn⟩ := withdrawK_zeroIns_tail (Nat.le_trans hstack.2 (Nat.le_trans hStA.2 hSpHi))
    (hexitCapLimit_1.trans hCt) hT
  obtain ⟨hRS, hPS⟩ := hBurn pool receipt rfl rfl hPM hRM hDisj
  exact ⟨hTr, hRS, hPS⟩

/-- Issue #98 Item 4 (`RequestWithdraw`): a mismatched `marketId` forces `exitCapPayout = 0` so LPs can still
    queue and complete zero-payout exits. -/
theorem insuranceModule_requestWithdraw_mismatched_marketId_zero_cap {input : Ptr} {k : UInt8} {s s' : SvmState}
    (hSpLo : 48 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hK : peekPoolKind input s = .ok k s) (h : InsuranceModule.handleRequestWithdraw input s = .ok () s') :
    ∃ (pool receipt owner mkt : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      parseStrict4 input PErr.aliasedAccounts s = .ok (pool, receipt, owner, mkt, ix, progId) s ∧
      (inAccMem (AccountView.dataPtr receipt) InsRecOff.size.toNat →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) ≠
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0) := by
  obtain ⟨pool, receipt, owner, mkt, ix, progId, hP, _, hNz⟩ :=
    compiled_requestWithdraw_live_binds_marketId hSpLo hSpHi hK h
  refine ⟨pool, receipt, owner, mkt, ix, progId, hP, fun hR hNe => ?_⟩
  by_cases hNZ : s'.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) = 0
  · exact hNZ
  · exact absurd (hNz hR hNZ).2.2.2 hNe


def CoreBufDepositCpiContract (percProgId : Pubkey) (hCpi : VerifyCpiHandler) : Prop :=
  credit.contract percProgId hCpi IxOp.depositBuffer MktOff.buffer

theorem cpiDepositBuffer_ok
    {pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg : AccountView} {accs7 : Ptr} {amount : UInt64}
    {s s' : SvmState} (hSpLo : 560 < s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hLink : s.linkedCalleeProgs = [])
    (table : CoreAccountTable s accs7 dex mkt owner srcTok mint vaultPda tokProg)
    (hMktOwn : accOwner s mkt = accKey s percProg)
    (hMktLen : MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat)
    (hLayout : InsDepositLayoutOk s pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg)
    (hCore : CoreBufDepositCpiContract (accKey s percProg) s.cpiHandler)
    (h : cpiDepositInsurance percProg accs7 amount IxOp.depositBuffer s = .ok () s') :
    credit.effects s s s' pool receipt mkt MktOff.buffer amount :=
  cpiDepositCore_ok (by decide) hSpLo hSpHi hLink table hMktOwn hMktLen hLayout hCore h

/-- Kind-one deposits derive cash growth and share growth from the compiled handler. -/
theorem compiled_bufferDeposit_growth {input : Ptr} {s s' : SvmState}
    (room : 672 < s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (kind : peekPoolKind input s = .ok 1 s) (run : handleDeposit input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
      (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault
          a.tokenProgram a.core → s.linkedCalleeProgs = [] →
        CoreBufDepositCpiContract (accKey s a.core) s.cpiHandler →
        (s'.readU64 (a.market.dataPtr + MktOff.buffer)).toNat =
          (s.readU64 (a.market.dataPtr + MktOff.buffer)).toNat + (s.readU64 (a.ix.ptr + 1)).toNat ∧
        (s.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤
          (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat) := by
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hP, h10, hIx9,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _, _, _, _, _, _, _, _, _, _, _, _, _, hTail⟩ :=
    depositK_run ⟨by omega, hi⟩ (runOfPoolKind (g := handleDepositK) kind run)
  refine ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    ⟨hP, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩, fun hL hLk hCore => ?_⟩
  obtain ⟨_, _, hNW, hI, _, _, hS', _, _, _, _, hGrow⟩ := hTail room hL hLk hCore
  exact ⟨(congrArg UInt64.toNat hI).trans (u64_add_toNat_noWrap hNW), hS'.symm ▸ hGrow⟩

end Percolator.Verify.TypedInsuranceSpecs
