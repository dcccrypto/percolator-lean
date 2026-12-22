/- Compiled insurance-handler contracts and their refinement into insurance pool traces. -/
import LeanSVM.Verify.SharePool
import LeanSVM.Verify.SharePoolAuto
import LeanSVM.Verify.UInt64ArithAuto
import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.TypedToken2022Guard
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator Percolator.InsuranceModule
open LeanSVM.Verify.CpiInvokeAuto (signedCall_of_checked resolveMeta)
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_readU64 stackOnly_of_memEqOutside)
open LeanSVM.Verify.TxCpiFrameAuto (CfgEq)
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsuranceSpecs
private theorem peel_opt {α β : Type} {c : Prop} [Decidable c] {m : SolanaM α} {d v : α}
    {f : α → SolanaM β} {r : β} {s t : SvmState} (hs : ∀ x u, m s = .ok x u → x = v ∧ u = s)
    (h : (if c then m >>= f else pure d >>= f) s = .ok r t) : f (if c then v else d) s = .ok r t := by
  by_cases hc : c
  · obtain ⟨x, u, h1, h2⟩ := (bind_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using h)
    obtain ⟨rfl, rfl⟩ := hs x u h1
    simpa only [hc, ↓reduceIte] using h2
  · simpa only [hc, ↓reduceIte, pure_bind] using h
theorem Kit.peel_optLoadBool {β : Type} {c : Bool} {m off : Ptr} {f : UInt64 → SolanaM β}
    {r : β} {s s' : SvmState} (h : (if c = true then loadU64 m off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if c = true then s.readU64 (m + off) else 0) s = .ok r s' := peel_opt (fun _ _ e => (loadU64_ok_iff ..).mp e) h
open Kit
/-- Optional minimum decoding is a pure read and preserves the entry state. -/
theorem withdrawMinRead {β : Type} {c : Bool} {ptr : Ptr} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (h : (if c = true then loadU64 ptr 9 >>= f else pure 0 >>= f) s = .ok r t) :
    f (if c = true then s.readU64 (ptr + 9) else 0) s = .ok r t := peel_optLoadBool h
/-! ### Handler execution lemmas -/
theorem runOfPoolKind {input : Ptr} {k : UInt8} {g : UInt8 → Ptr → SolanaM Unit} {s s' : SvmState}
    (hK : peekPoolKind input s = .ok k s) (h : (peekPoolKind input >>= fun k' => g k' input) s = .ok () s') :
    g k input s = .ok () s' :=
  let ⟨_, _, p, tail⟩ := (do_bind_ok_iff ..).mp h
  let ⟨hk, hs⟩ := SvmStep.ok.inj (hK.symm.trans p)
  hk ▸ hs ▸ tail
def inAccMem (p : Ptr) (len : Nat) : Prop := WireAuto.CpiBufAuto.inAccMem p len
theorem Kit.stack_frame_readU64 {s t : SvmState} {p : Ptr} (hm : inAccMem p 8)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : t.readU64 p = s.readU64 p :=
  stackOnly_preserves_readU64 (stackOnly_of_memEqOutside h) hm
theorem Kit.stackWord {s t : SvmState} {p size off : Ptr} (valid : SpanValid p size)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) (fit : off.toNat + 8 ≤ size.toNat) :
    t.readU64 (p + off) = s.readU64 (p + off) := stack_frame_readU64 (inAccMem_sub valid fit) h
theorem Kit.stack_frame_readU32 {s t : SvmState} {p : Ptr} (hm : inAccMem p 4)
    (h : memEqOutside t.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) : t.readU32 p = s.readU32 p :=
  DispatchFrameTactic.memEqOutside_readU32 h (Nat.le_of_lt hm.2) fun _ hx => Nat.not_lt.mpr (Nat.le_trans hm.1 hx.1)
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
abbrev Kit.poolSignerBytes := @TypedInsCpiForward.insSeedBytes
theorem Kit.poolSeedGroup {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} {s s' : SvmState} (hNe : sbuf ≠ 0)
    (hB : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat) (hMk : inAccMem mk 32) (hCd : inAccMem cd 8)
    (hDl : sbuf.toNat + 176 ≤ dl.toNat ∧ dl.toNat + 8 < 2 ^ 64)
    (h : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () s') :
    (∀ {lo hi s₀}, lo.toNat ≤ sbuf.toNat → sbuf.toNat + 176 ≤ hi.toNat → CpiInvokeAuto.CpiScratchFrame lo hi s₀ s →
      CpiInvokeAuto.CpiScratchFrame lo hi s₀ s') ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧
      s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
      memEqOutside s'.mem s.mem (inSpanNat sbuf 176) ∧ ∀ {s₀ : SvmState},
      memEqOutside s.mem s₀.mem (fun x => x.toNat < STACK_MEM_HI.toNat) → decodeSignerSeedGroup s'.mem
      (s'.readU64 (sbuf + 80)) (s'.readU64 (sbuf + 80 + 8)).toNat = some (poolSignerBytes tag (readPubkey s₀ mk)
      (s₀.readU64 cd) (s.readU64 dl) bump) := by
  have ⟨step, ⟨_, _, link⟩, fr, sd⟩ := TypedInsCpiForward.poolSeedGroup hNe hB hMk hCd hDl h
  have ⟨pid, priv, ol⟩ := TypedInsCpiForward.poolSeed_cfg h
  exact ⟨step, pid, priv, ol, link, fr, sd⟩
def Kit.DepositPricing (amount total nav minted newTotal : Nat) : Prop :=
  (total = 0 ∧ DEAD_INS_SHARES.toNat < amount ∧ minted = amount - DEAD_INS_SHARES.toNat ∧ newTotal = nav + amount ∧
    DEAD_INS_SHARES.toNat + minted ≤ newTotal) ∨
  (0 < total ∧ 0 < nav ∧ 0 < minted ∧
    minted = (if nav < 2 ^ 64 then (amount * total) / nav else ((amount / 2) * total) / ((nav + 1) / 2)) ∧
    minted ≤ (amount * total) / nav ∧ newTotal = total + minted)
theorem Kit.deposit_cpi_trace {core : AccountView} {accs amount : UInt64} {op : UInt8} {s s' : SvmState}
    (h : cpiDepositInsurance core accs amount op s = .ok () s') :
    ∃ inv, s'.cpiTrace.getLast? = some inv ∧ inv.seedsLen = 0 ∧ inv.infos.length = 7 := by
  iterate 25 obtain ⟨_, _, _, h⟩ := (do_bind_ok_iff ..).mp h
  rw [(signedCall_of_checked h).trace]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
  exact ⟨_, rfl, rfl, rfl⟩
theorem Kit.takeAllocation {β : Type} {n : UInt64} {f : Ptr → SolanaM β} {r : β} {s t : SvmState}
    (h : (stackAlloc n >>= f) s = .ok r t) : ∃ p u, f p u = .ok r t := let ⟨p, u, _, h⟩ := (bind_ok_iff ..).mp h
  ⟨p, u, h⟩
theorem peel_optLoad {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt64 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if len ≥ n then loadU64 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU64 (p + off) else 0) s = .ok r s' := peel_opt (fun _ _ e => (loadU64_ok_iff ..).mp e) h
theorem peel_optLoadU8 {β : Type} {len n : UInt64} {p off : Ptr} {f : UInt8 → SolanaM β} {r : β} {s s' : SvmState}
    (h : (if len ≥ n then loadU8 p off >>= f else pure 0 >>= f) s = .ok r s') :
    f (if len ≥ n then s.readU8 (p + off) else 0) s = .ok r s' := peel_opt (fun _ _ e => (loadU8_ok_iff ..).mp e) h
theorem deposit_at_combined_nav_preserves_both (I F S amt : Nat) :
    let minted := (amt * S) / (I + F)
    (I + F) * (S + minted) ≤ (I + F + amt) * S ∧ I * (S + minted) ≤ (I + amt) * S :=
  (SharePoolAuto.deposit_floor_nonDilutive (Nat.le_add_right I F) rfl).symm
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
  | deposit (I F S amt m : Nat) (res : Bool) (hNav : 0 < I + F) (hM : m ≤ (amt * S) / (I + F)) :
      InsPoolStep maxFrontBps (I, F, S, res) (I + amt, F, S + m, res)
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
    InsPoolTrace maxFrontBps st0 st2 := Star.trans h1 h2
def cpiMetaInfo (mem : UInt64 → UInt8) (inv : CpiInvocation) (i : Nat) : Option CpiAccountInfo :=
  ((decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[i]?).bind fun m => resolveCpiInfo mem inv m.pubkeyPtr
structure Kit.CashChange where (allowed : UInt64 → UInt64 → Prop) (update : UInt64 → UInt64 → UInt64)
def Kit.credit : CashChange := ⟨fun c a => c.toNat + a.toNat < 2 ^ 64, (· + ·)⟩
def Kit.debit : CashChange := ⟨fun c a => a.toNat ≤ c.toNat, (· - ·)⟩
def Kit.CashChange.contract (change : CashChange) (pid : Pubkey) (handler : VerifyCpiHandler)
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
  obtain ⟨⟨receipt, owner, ix, progId⟩, hparse, h⟩ := LeanSVM.Verify.SymExec.step_parseStrict2 h
  simp only [InsuranceModule.closeAction, InsuranceModule.closeQuery, InsuranceModule.closeWrites,
    LeanSVM.Verify.Query.Close.runNoClock, LeanSVM.Verify.Query.Close.run, LeanSVM.Verify.Query.Close.tail,
    LeanSVM.Verify.Query.run_bind, LeanSVM.Verify.Query.check,
    LeanSVM.Verify.Query.same, LeanSVM.Verify.Query.Key.ptr, LeanSVM.Verify.Query.size,
    LeanSVM.Verify.Query.writable, LeanSVM.Verify.Query.signer, LeanSVM.Verify.Query.tag,
    LeanSVM.Verify.Query.word, LeanSVM.Verify.Query.Event.emit,
    LeanSVM.Writes.put, LeanSVM.Writes.nil, bind_assoc, pure_bind] at h
  svm_symexec h
  refine ⟨receipt, owner, ix, progId, hparse, hreq_4, hreq_5, hreq_7, hreq_8, hreq_9, ?_⟩
  intro hrec hown hrl hd1 hd2
  have h1 : s'.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) =
      s₁₇.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) := by svm_frame_close
  have h0 : s₁₇.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_CLOSED := by
    have h64 : s₁₇.readU64 (AccountView.dataPtr receipt + 0) = MAGIC_CLOSED.toUInt64 := by svm_frame_close
    rw [InsRecOff.magic, SvmState.readU32_eq_readU64_toUInt32, h64]
    decide
  exact h1.trans h0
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
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub)
structure InsDepositLayoutOk (s : SvmState) (pool receipt owner dex mkt srcTok mint vaultPda tokProg percProg :
    AccountView) : Prop extends LiquidityLayout s pool receipt dex mkt percProg [dex, mkt, owner, srcTok, mint,
    vaultPda, tokProg] [dex, mkt, owner, srcTok, mint, vaultPda, tokProg] where
  /-- A deposit always runs the Core CPI, which passes the market as writable, and Agave rejects a CPI that
      escalates it. On a serialized transaction this is `metaIsWritable` of the market's meta. -/
  mktCallerWritable : SplTokenSpecs.accCallerWritable s mkt = true
structure InsWithdrawLayoutOk (s : SvmState) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg :
    AccountView) : Prop extends LiquidityLayout s pool receipt dex mkt percProg [dex, mkt, destTok, mint, vaultPda,
    tokProg] [dex, mkt, pool, destTok, mint, vaultPda, tokProg] where
  poolNotCoreOwned : accOwner s pool ≠ accKey s percProg
end Percolator.Verify.AbstractInsuranceSpecs
namespace Percolator.Verify.TypedModuleMathAndIns
open AbstractInsuranceSpecs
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

def insDepositMint65Nat (total cash fronted amount : Nat) : Nat :=
  if total = 0 then amount - DEAD_INS_SHARES.toNat
  else if cash + fronted = 0 then 0
  else if cash + fronted < 2 ^ 64 then (amount * total) / (cash + fronted)
  else ((amount / 2) * total) / ((cash + fronted + 1) / 2)

def InsLiquidityAccounts.DepositPost (a : InsLiquidityAccounts) (s s' : SvmState) : Prop :=
  let p := a.pool.dataPtr
  let r := a.receipt.dataPtr
  let m := a.market.dataPtr
  let amount := (s.readU64 (a.ix.ptr + 1)).toNat
  let cash := (s.readU64 (m + MktOff.insurance)).toNat
  let fronted := (s.readU64 (m + MktOff.insFronted)).toNat
  let total := (s.readU64 (p + InsPoolOff.totalShares)).toNat
  let prior := if s.readU32 (r + InsRecOff.magic) = 0 then 0 else (s.readU64 (r + InsRecOff.shares)).toNat
  let minted := insDepositMint65Nat total cash fronted amount
  0 < minted ∧ (s'.readU64 (r + InsRecOff.shares)).toNat = prior + minted ∧
  (s'.readU64 (p + InsPoolOff.totalShares)).toNat = (if total = 0 then cash + fronted + amount else total + minted) ∧
  (s'.readU64 (m + MktOff.insurance)).toNat = cash + amount ∧ (s'.readU64 (m + MktOff.insFronted)).toNat = fronted
def InsDepositSpec (input : Ptr) (s s' : SvmState) : Prop :=
  ∃ a : InsLiquidityAccounts, a.Parsed input s ∧
    (InsDepositLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
      s.linkedCalleeProgs = [] →
      CoreInsDepositCpiContract (accKey s a.core) s.cpiHandler → a.DepositPost s s')
end Percolator.Verify.TypedModuleMathAndIns
namespace Percolator.Verify.AbstractInsuranceSpecs
open Kit
set_option hygiene false in
scoped macro "insAccounts% " tok:ident ", " body:term : term =>
  `(∃ (n : UInt64) (pool receipt owner dex mkt $tok:ident mint vaultPda tokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr), $body)
set_option hygiene false in
scoped macro "cursorChain% " tok:ident ", " rest:term : term =>
  `(AccountView.nextCursor pool s = .ok receipt s ∧ AccountView.nextCursor receipt s = .ok owner s ∧
    AccountView.nextCursor owner s = .ok dex s ∧ AccountView.nextCursor dex s = .ok mkt s ∧
    AccountView.nextCursor mkt s = .ok $tok s ∧ AccountView.nextCursor $tok s = .ok mint s ∧
    AccountView.nextCursor mint s = .ok vaultPda s ∧ AccountView.nextCursor vaultPda s = .ok tokProg s ∧
    AccountView.nextCursor tokProg s = .ok percProg s ∧ $rest)
set_option hygiene false in
scoped macro "poolChecks% " rest:term : term =>
  `(s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ accOwner s pool = readPubkey s progId ∧
    s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL ∧
    accKey s percProg = readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg) ∧
    accKey s mkt = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market) ∧ $rest)
theorem LiquidityLayout.spans {s pool rec dex mkt perc ps rs}
    (hL : LiquidityLayout s pool rec dex mkt perc ps rs) :
    SpanValid (AccountView.dataPtr pool) InsPoolOff.size ∧ SpanValid (AccountView.dataPtr rec) InsRecOff.size ∧
      SpanValid (AccountView.dataPtr mkt) MktOff.size :=
  ⟨inAccMem_sub hL.poolMem (by decide), inAccMem_sub hL.recMem (by decide), inAccMem_sub hL.mktMem (by decide)⟩
def Kit.CoreAccountTable (s : SvmState) (p : Ptr) (dex mkt auth token mint vault program : AccountView) :=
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
    exact ⟨rfl, CfgEq.refl _⟩
  refine ⟨accs7, s₈, regs.1 ▸ (by omega), regs.2, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h⟩
  all_goals svm_frame_close
theorem Kit.disjointSlotHeader {s : SvmState} {a q w : UInt64} (h : accSlotDisjointFrom s a q w.toNat) :
    SpanValid a 88 ∧ spansDisjoint a 88 q w := by
  obtain ⟨h1, -, h3, h4⟩ := h
  simp only [SpanValid, spansDisjoint, UInt64.reduceToNat] at *
  exact ⟨⟨h1, by omega⟩, by omega⟩
private theorem accSlotDisjointFrom.field {s : SvmState} {a p off : Ptr} {w : Nat}
    (h : accSlotDisjointFrom s a p w) (valid : inAccMem p w) (fit : off.toNat + 8 ≤ w) :
    accSlotDisjointFrom s a (p + off) 8 :=
  have := valid.2
  have := u64_add_toNat_noWrap (a := p) (b := off) (by omega)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.imp (fun l => Nat.le_trans l (by omega)) (fun r => Nat.le_trans (by omega) r)⟩
def Kit.coreMetas (dex mkt auth token mint vault program : AccountView) : List CpiInvokeAuto.MetaEntry :=
  [(dex, 1, 0), (mkt, 1, 0), (auth, 0, 1), (token, 1, 0), (mint, 0, 0), (vault, 1, 0), (program, 0, 0)]
def Kit.writeCoreCall (buf : Ptr) (pp a0 a1 a2 a3 a4 a5 a6 : AccountView) (op : UInt8) (amt : UInt64) :
    SolanaM Unit :=
  storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amt >>= fun _ =>
  writeMetasList (buf + 40) (coreMetas a0 a1 a2 a3 a4 a5 a6) >>= fun _ =>
  writeInfosList (buf + 152) [a0, a1, a2, a3, a4, a5, a6] >>= fun _ =>
  CPI.writeInstruction buf pp.keyPtr (buf + 40) 7 (buf + 544) 9
theorem Kit.writeCoreCall_linked {buf : Ptr} {pp a0 a1 a2 a3 a4 a5 a6 : AccountView} {op : UInt8}
    {amt : UInt64} {s u : SvmState} (h : writeCoreCall buf pp a0 a1 a2 a3 a4 a5 a6 op amt s = .ok () u) :
    u.linkedCalleeProgs = s.linkedCalleeProgs := by
  simp only [writeCoreCall, bind_ok_iff] at h
  obtain ⟨⟨⟩, s1, h1, ⟨⟩, s2, h2, ⟨⟩, s3, h3, ⟨⟩, s4, h4, h5⟩ := h
  exact ((CpiStaging.CfgKept.writeInstruction h5).trans <| (CpiStaging.CfgKept.writeInfosList _ _ h4).trans <|
    (CpiStaging.CfgKept.writeMetasList _ _ h3).trans <| (CpiStaging.CfgKept.storeU64 h2).trans <| .storeU8 h1).2.2
def Kit.CashChange.effects (change : CashChange) (s pre post : SvmState)
    (pool receipt market : AccountView) (off amount : UInt64) : Prop :=
  let cash := s.readU64 (market.dataPtr + off)
  change.allowed cash amount ∧ post.readU64 (market.dataPtr + off) = change.update cash amount ∧
    post.readU64 (market.dataPtr + MktOff.insFronted) = s.readU64 (market.dataPtr + MktOff.insFronted) ∧
    post.readU8 (market.dataPtr + MktOff.status) = s.readU8 (market.dataPtr + MktOff.status) ∧
    post.readU64 (pool.dataPtr + InsPoolOff.totalShares) = pre.readU64 (pool.dataPtr + InsPoolOff.totalShares) ∧
    ∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
      post.readU64 (receipt.dataPtr + roff) = pre.readU64 (receipt.dataPtr + roff)
theorem Kit.marketCpiEffects {s u t s' : SvmState} {buf sp sl off amt : Ptr} {change : CashChange}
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
      t.callerSlotPrivileges t.slot t.epochStartTimestamp t.epoch t.leaderScheduleEpoch t.unixTimestamp t.rent
      t.callerSlotOrigDataLens
    (SplTokenSpecs.accCallerWritable s mkt = true → change.effects s s s' pool receipt mkt off amt) ∧
      (∀ roff : UInt64, roff.toNat + 8 ≤ InsRecOff.size.toNat →
        s'.readU64 (receipt.dataPtr + roff) = s.readU64 (receipt.dataPtr + roff)) ∧
      isProgInv (accKey s pp) t.mem inv ∧ inv.dataLen = 9 ∧
      t.mem inv.dataPtr = op ∧ memReadU64 t.mem (inv.dataPtr + 1) = amt ∧
      memEqOutside u.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat) := by
  intro inv
  have ⟨vp, vr, marketSpan⟩ := layout.spans
  have mems : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], inAccMem a 88 := fun a ha =>
    (disjointSlotHeader (w := InsRecOff.size) (layout.cpiDisjRec a ha)).1
  have wins : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], CpiInvokeAuto.AccWindow a := fun a ha => .of_inAccMem (mems a ha)
  have b : CpiInvokeAuto.CpiScratchBudget s reserve buf := ⟨⟨Nat.le_of_lt lo, hi⟩, UInt64.lt_iff_toNat_lt.mpr lo, hbuf⟩
  have hB := (b.fit0 hr).2
  let L := CpiInvokeAuto.metasFirstLayout buf (coreMetas a0 mkt a2 a3 a4 a5 a6) [a0, mkt, a2, a3, a4, a5, a6] sp sl
  obtain ⟨_, _, _, u', hOp, hM, hV, hX, -, scU, -, mR, iR, hdr, ready, -⟩ := CpiStaging.stageWord (L := L) (km := 40)
    (ki := 152) (kd := 544) pp op amt b (b.fits_metasFirst (Nat.le_trans (by decide : 40 + 16 * 7 + 56 * 7 ≤ 560) hr)
    (by decide : 7 ≤ 255) (by decide : 7 ≤ 255)) mems rfl rfl rfl (by decide)
    (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl) (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hr)
  obtain ⟨_, _, h1, h2⟩ := (bind_ok_iff ..).mp hOp
  obtain rfl := (SvmStep.ok.inj (hW.symm.trans ((bind_ok_iff ..).mpr ⟨_, _, h1, (bind_ok_iff ..).mpr ⟨_, _, h2,
    (bind_ok_iff ..).mpr ⟨_, _, hM, (bind_ok_iff ..).mpr ⟨_, _, hV, hX⟩⟩⟩⟩))).2
  have wire := CpiInvokeAuto.CpiInvokeSpec.of_slices (L := L) (program := pp) (ix := ⟨buf + 544, 9⟩) (scT scU)
      (mR.preserve hfr fun x (hx : inSpanNat (buf + 40) (16 * 7) x) => by svm_frame_arith)
      (iR.preserve hfr fun x (hx : inSpanNat (buf + 152) (56 * 7) x) => by svm_frame_arith)
      (hdr.preserve hfr fun x hx => by svm_frame_arith)
  have signed := CpiInvokeAuto.signedCall_of_run (call := L.call) hI
  have above (p : Ptr) (hp : inAccMem p 8) : memReadU64 t.mem p = s.readU64 p :=
    readU64_eq_of_memEqRange (s1 := { t with mem := t.mem }) (Nat.le_of_lt hp.2) fun x hx =>
      wire.above x (Nat.le_trans hi (Nat.le_trans hp.1 hx.1))
  have ⟨kop, kamt⟩ := List.cons.inj
    (ready.of_eqOn (t := t) fun x (hx : inSpanNat _ 9 x) => hfr x (by svm_frame_arith)).2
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
    (wire.lookup_inAccMem hi mM mems (List.mem_cons_of_mem _ List.mem_cons_self) (i := 1) (w := 1) (sg := 0)
      rfl).trans found
  have slot := (layout.cpiDisjRec mkt (by simp)).2.2.1
  have wb (wrt : SplTokenSpecs.accCallerWritable s mkt = true) (o : UInt64) (fit : o.toNat + 8 ≤ MktOff.size.toNat) :=
    signed.writeback_view_owned_u64 wire hi (wins mkt (by simp)) (.of_inAccMem layout.percMem) wins (i := 1) rfl found
      (by decide) wrt hO (by omega) (off := o) (Nat.le_trans fit hL)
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
  have keep (p : Ptr) (hp : inAccMem p 8) (hall : ∀ a ∈ [a0, mkt, a2, a3, a4, a5, a6], accSlotDisjointFrom s a p 8 ∨
      (accOwner s a ≠ accKey s pp ∧ a.toNat + 80 ≤ p.toNat)) : s'.readU64 p = s.readU64 p :=
    (readU64_eq_of_memEqRange (Nat.le_of_lt hp.2) (wire.preserve_window sframe hi (Nat.le_trans hi hp.1) hp.1 wins
      fun a ha x hx => Or.inr <| by
        have ⟨lam, _, _, dat⟩ := CpiInvokeAuto.AccWindow.field_addrs (mems a ha)
        simp only [inSpan, UInt64.reduceToNat] at hx
        exact (hall a ha).elim
          (fun ⟨_, _, lim, sep⟩ => sep.elim (fun r => CpiInvokeAuto.AccWindow.disjoint_above (s := s) (mems a ha)
            (by omega) (by omega) (mode := cpiModeOf t (L.call.inv t))) fun l => CpiInvokeAuto.AccWindow.disjoint_below
            (s := s) (mems a ha) (by omega) (by omega) (mode := cpiModeOf t (L.call.inv t)))
          fun ⟨foreign, after⟩ => ⟨Or.inr (by omega), Or.inl ⟨wire.not_owned_of_accOwner hi (wins a ha)
            (.of_inAccMem layout.percMem) foreign, by
              simp only [cpiModeOf, hTl, hLk, List.contains_nil]
              rfl⟩⟩)).symm
  have receiptKept (roff : UInt64) (ho : roff.toNat + 8 ≤ InsRecOff.size.toNat) :=
    keep _ (inAccMem_sub vr ho) (fun a ha => Or.inl ((layout.cpiDisjRec a ha).field vr ho))
  refine ⟨fun wrt => ⟨ok, (wb wrt _ fit).trans cash, (wb wrt _ (by decide)).trans front,
    (signed.writeback_view_owned_u8 wire hi (wins mkt (by simp)) (.of_inAccMem layout.percMem) wins (i := 1) rfl found
      (by decide) wrt hO (by omega) (off := MktOff.status)
      (Nat.lt_of_lt_of_le (by decide) hL)).trans (status.trans
      (wire.above _ (Nat.le_trans hi (inAccMem_sub marketSpan (off := MktOff.status) (w := 1) (by decide)).1))),
    keep _ (inAccMem_sub vp (by decide)) fun a ha => (cover a ha).elim (fun m => Or.inl (layout.cpiDisjPool a m))
      fun ⟨rfl, f⟩ => Or.inr ⟨f, by svm_frame_arith⟩, receiptKept⟩, receiptKept,
    hPI, wire.dataLen, hOp, hAmt, fun x hx => scU.agreeAccMem hi x (Nat.le_of_not_lt hx)⟩
theorem Kit.cpiDepositCore_ok {op : UInt8} {off : UInt64} (fit : off.toNat + 8 ≤ MktOff.size.toNat)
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
  exact (marketCpiEffects hLayout.toLiquidityLayout (fun _ h => Or.inl h) fit hbuf hSpLo hSpHi (by decide) hW id
    (fun _ _ => rfl) hMktOwn hMktLen hCore hLink hUl (signedCall_of_checked h).run).1
    hLayout.mktCallerWritable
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
    (hNS : SplTokenSpecs.accCallerSigner s pool = false) (hSlot : AgaveAuto.CallerSlotConsistent s pool)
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
  obtain ⟨-, -, -, -, -, -, -, (f5 : memEqOutside s5.mem s₄.mem (inSpanNat (buf + 40) 10))⟩ :=
    writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, (f6 : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51))⟩ :=
    writeAccountInfo_ok_spec (buf + 56) pool s5 s6 (by svm_frame_arith) h6
  obtain ⟨-, -, -, -, -, k8, k16, -, -, (f7 : memEqOutside s7.mem s6.mem (inSpanNat buf 40))⟩ :=
    writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  obtain ⟨-, cid, pv8, ol8, -, f8, sd⟩ := poolSeedGroup
    (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (by svm_frame_arith) hMk hCd ⟨by svm_frame_arith, by svm_frame_arith⟩ h8
  simp only [u64_add_0] at hs₂ hs₃
  simp only [u64_add_assoc, UInt64.reduceAdd] at hs₄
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
  have hCfg7 : TxCpiFrameAuto.CfgEq s s7 := by
    have c7 := ((TxCpiFrameAuto.writeMeta_post (by svm_frame_arith) h5).1.cfg.trans
      (TxCpiFrameAuto.writeAccountInfo_post (by svm_frame_arith) h6).1.cfg).trans
      (TxCpiFrameAuto.writeInstruction_post (by svm_frame_arith) h7).1.cfg
    have c4 : TxCpiFrameAuto.CfgEq s s₄ := by
      subst hs₄ hs₃ hs₂ hs₁
      exact CfgEq.refl _
    exact c4.trans c7
  have hAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s8.mem x = s.mem x := fun x hx =>
    (by svm_frame_close : memEqOutside s8.mem s.mem (fun x => x.toNat < STACK_MEM_HI.toNat)) x (Nat.not_lt.mpr hx)
  have hMeta0 : CpiInvokeAuto.cpiMetaInfo s8.mem (CpiCallArgs.inv ⟨buf, buf + 56, 1, buf + 128 + 80, 1⟩ s8) 0 =
      some (expectedCpiInfo s (buf + 56) pool) := by
    unfold CpiInvokeAuto.cpiMetaInfo resolveCpiInfo resolveKey cpiInfoPool
    dsimp only [CpiCallArgs.inv, decodeCpiInvocation]
    rw [entry, show (1 : UInt64).toNat = 0 + 1 from rfl, hInf]
    simp [cpiInfoKey, expectedCpiMeta, expectedCpiInfo]
  obtain ⟨info, hMeta0', rights⟩ := resolveMeta signed.privileges entry (Or.inr ⟨_, hMeta0⟩) fun info' hInfo' => by
    obtain rfl := Option.some.inj (hMeta0.symm.trans hInfo')
    exact hSlot.to_match (u := s8) hAbv
      (by simp only [CpiCallArgs.inv, decodeCpiInvocation, ol8.trans hCfg7.lengths]) rfl rfl
  obtain rfl := Option.some.inj (hMeta0.symm.trans hMeta0')
  have hNoSig : (cpiCallerPrivileges s.callerSlotPrivileges s8.mem (expectedCpiInfo s (buf + 56) pool)).1 = false := by
    rw [SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi (acc := pool) rfl rfl hPool.1
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hPool.2) hAbv]
    exact hNS
  rw [← pv8.trans hCfg7.privileges] at hNoSig
  have hSig : cpiSignedBySeeds s8.mem s8.callerProgramId pool.keyPtr (buf + 128 + 80) 1 = true :=
    (rights.signer rfl).resolve_left (Bool.eq_false_iff.mp hNoSig)
  have hD := signedBySeeds_one_derive (fun e => absurd (congrArg UInt64.toNat e) (by svm_frame_arith))
    (sd (s₀ := s) (by svm_frame_close)) hSig
  obtain ⟨⟨hMk1, hMk2⟩, ⟨hCd1, hCd2⟩, ⟨hP1, hP2⟩⟩ := And.intro hMk (And.intro hCd hPool)
  have eDl : s7.readU64 (buf + 304) = delay := by svm_frame_close
  have eKey : memReadBytes s8.mem pool.keyPtr 32 = pubkeyToBytes (accKey s pool) :=
    (memReadBytes_32_eq_pubkeyToBytes ..).trans
      (congrArg pubkeyToBytes (show readPubkey s8 pool.keyPtr = readPubkey s pool.keyPtr by svm_frame_close))
  rwa [eDl, cid, hCfg7.caller, eKey] at hD
theorem Kit.minShares_deposit_nat (oRS oMin newRec : UInt64) :
    (if oRS == 0 then newRec else if oMin <= newRec then oMin else newRec).toNat =
      if oRS.toNat = 0 then newRec.toNat else min oMin.toNat newRec.toNat := by
  split
  all_goals
    split
    all_goals svm_u64_arith
theorem Kit.cpiTrace_mulDiv64 (a b d : UInt64) : PreservesCpiTrace (Math.mulDiv64 a b d) := fun _ _ _ h =>
  (MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ h).elim (· ▸ rfl) (· ▸ rfl)
theorem Kit.cpiTrace_log64 (a b c d e : UInt64) : PreservesCpiTrace (log64 a b c d e) := fun _ _ _ h => by
  cases h
  rfl
theorem Kit.ins_clock_cpi {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      u.cpiTrace = s.cpiTrace ∧ f s.slot u = .ok r t := by
  unfold InsuranceModule.getClockSlot at run
  obtain ⟨w, hw, hF, hS, hn⟩ := AgaveAuto.step_getClockSlot (f := f) (r := r) (t := t) room <| by
    unfold LeanSVM.getClockSlot LeanSVM.getClock
    simpa only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] using run
  obtain ⟨_, _, e⟩ := TypedToken2022Guard.getClockSlot_plain hw
  exact ⟨w, e ▸ CfgEq.refl _, hF, hS, e ▸ rfl, hn⟩
theorem ins_clock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (InsuranceModule.getClockSlot >>= f) s = .ok r t) :
    ∃ u, CfgEq s u ∧ SymExec.SymFrame (fun _ => False) s u ∧ StackStep s u 40 ∧
      f s.slot u = .ok r t :=
  let ⟨u, hc, hF, hS, _, hf⟩ := ins_clock_cpi room run
  ⟨u, hc, hF, hS, hf⟩
abbrev moduleWrites (pool receipt : AccountView) (x : Ptr) :=
  inSpan (AccountView.dataPtr receipt) InsRecOff.size x ∨ inSpan (AccountView.dataPtr pool + InsPoolOff.totalShares) 8 x
theorem LiquidityLayout.transport {s t : SvmState} {pool receipt dex mkt core : AccountView} {ps rs}
    (hL : LiquidityLayout s pool receipt dex mkt core ps rs) (frame : MemStackOr s t (moduleWrites pool receipt))
    (priv : t.callerSlotPrivileges = s.callerSlotPrivileges) (incl : ps ⊆ rs) (cover : ∀ a ∈ rs, a = pool ∨ a ∈ ps)
    (dexIn : dex ∈ rs) (mktIn : mkt ∈ rs) :
    LiquidityLayout t pool receipt dex mkt core ps rs ∧ accKey t core = accKey s core ∧
      (∀ a ∈ rs, WireAuto.CpiBufAuto.HdrEq s t a) ∧ AccMemUnchanged s t mkt.dataPtr MktOff.size ∧
      SplTokenSpecs.accCallerWritable t mkt = SplTokenSpecs.accCallerWritable s mkt := by
  unfold moduleWrites at frame
  have coreSpan : SpanValid core 88 := hL.percMem
  have ⟨dataSpan, recSpan, marketSpan⟩ := hL.spans
  have ⟨_, _, _, _, _, _, rm, pm, cp, cr, _, _, _⟩ := hL
  have header (a) (ha : a ∈ rs) : WireAuto.CpiBufAuto.HdrEq s t a := by
    obtain ⟨hv, hd⟩ := disjointSlotHeader (w := InsRecOff.size) (hL.cpiDisjRec a ha)
    rcases cover a ha with rfl | h
    · svm_frame_close
    · have := (disjointSlotHeader (w := 8) (hL.cpiDisjPool a h)).2
      svm_frame_close
  have e : t.readU8 (mkt + ABI.accIsWritableOffset) = s.readU8 (mkt + ABI.accIsWritableOffset) := by
    obtain ⟨hv, hd⟩ := disjointSlotHeader (w := InsRecOff.size) (hL.cpiDisjRec mkt mktIn)
    rcases cover mkt mktIn with rfl | h
    · svm_frame_close
    · have := (disjointSlotHeader (w := 8) (hL.cpiDisjPool mkt h)).2
      svm_frame_close
  refine ⟨⟨hL.poolMem, hL.recMem, hL.mktMem, hL.percMem, (header mkt mktIn).dataLen.symm ▸ hL.mktDlNW,
    hL.poolRecDisj, hL.recMktDisj, hL.poolMktDisj, hL.percPoolDisj, hL.percRecDisj,
    fun a ha => by simpa only [accSlotDisjointFrom, (header a (incl ha)).dataLen] using hL.cpiDisjPool a ha,
    fun a ha => by simpa only [accSlotDisjointFrom, (header a ha).dataLen] using hL.cpiDisjRec a ha,
    (header dex dexIn).key.symm ▸ (header mkt mktIn).key.symm ▸ hL.dexMktKeyNe⟩,
    by svm_frame_close, header, by svm_frame_close, CpiCallerTransport.accCallerWritable_of_mem_eq priv e⟩
abbrev Kit.recInitShares (s : SvmState) (r : Ptr) : Nat :=
  if s.readU32 (r + InsRecOff.magic) = 0 then 0 else (s.readU64 (r + InsRecOff.shares)).toNat
abbrev Kit.DepPostBody (s s' : SvmState) (pool receipt mkt : AccountView) (ix : LeanSVM.ByteSlice) : Prop :=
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
     (0 < S ∧ 0 < I + F ∧ 0 < minted.toNat ∧
       minted.toNat = (if I + F < 2 ^ 64 then (amt * S) / (I + F) else ((amt / 2) * S) / ((I + F + 1) / 2)) ∧
       minted.toNat ≤ (amt * S) / (I + F) ∧ S' = S + minted.toNat ∧
       (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
       (I + F) * S' ≤ (I' + F') * S ∧ I * S' ≤ I' * S))
theorem Kit.peel_receipt_init {β : Type} {pool receipt owner : Ptr} {rMagic : UInt32}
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
  · refine ⟨s₄, hstack, ((show CfgEq s s₂ from hs₂ ▸ (CfgEq.zeroWords hzero : CfgEq s s₁)).trans
      (CfgEq.pubkeyCopy hcopy)).trans (CfgEq.pubkeyCopy hcopy_1), fun _ => by assumption,
      fun hv => ?_, h⟩
    have v : SpanValid (AccountView.dataPtr receipt) InsRecOff.size := hv
    have hzs := (zeroWords_spec _ _ s s₁ hv.2 hzero).2.2.2.2.2.2.2.2.1
    simp only [hc, ↓reduceIte]
    exact ⟨by svm_frame_close, (show s₄.readU64 _ = s₁.readU64 _ by svm_frame_close).trans
      (hzs InsRecOff.shares (by decide)), (show s₄.readU64 _ = s₁.readU64 _ by svm_frame_close).trans
      (hzs InsRecOff.minShares (by decide))⟩
  · exact ⟨s, .refl _ _, .refl _, fun h0 => absurd h0 hc, fun _ => ⟨.refl _ _, by simp [hc]⟩, h⟩
end Percolator.Verify.AbstractInsuranceSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsuranceSpecs."
