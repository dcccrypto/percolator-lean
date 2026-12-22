import LeanSVM.Verify.CpiReadback
import Percolator.Verify.AbstractToken2022VaultCpi
namespace Percolator.Verify.AbstractVaultSpecs
open LeanSVM.Verify.CpiReadback
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.AbstractToken2022VaultCpi
export Percolator.Verify.AbstractToken2022VaultCpi (Conserves TransferSlots vaultSlots rewardSlots
  StandardTransfer Authorization VaultPost PreGen SplPostGen PostGen Token2022RuntimeGuard
  tokenTransferChecked_tok22_frame tokenTransferCheckedSigned_tok22_frame
  present_of_data_size_pos token_slot_present)
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
theorem kernel_checkToken_iff (tok : AccountView) (s s' : SvmState) :
    checkTokenProg tok s = .ok () s' ↔
      (accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId) ∧ s' = s := by
  simpa [checkTokenProg, and_comm] using
    LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff tok PErr.invalidTokenProg s s'
/-- `Kernels.getClockSlot` and `LeanSVM.getClockSlot` agree on every successful read.
    The error code differs, and that code is irrelevant once `sysGetClock` returns 0. -/
theorem kernel_getClock_iff (slot : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok slot s' ↔
      LeanSVM.getClockSlot s = .ok slot s' := by
  unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
  simp only [bind_ok_iff, require_ok_iff, u64_add_0]
theorem frameDex (ctx s : SvmState) (p : Ptr) : Dex.read (withFrame ctx s) p = Dex.read s p := rfl
theorem frameMarket (ctx s : SvmState) (p : Ptr) : Market.read (withFrame ctx s) p = Market.read s p := rfl

theorem peel_vault_prefix {α : Type} {ctx : SvmState}
    {f : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr → SolanaM α} {r : α} {t : SvmState}
    (hB : AgaveTxBounds c metas signers ix) {err : UInt64}
    (run : (Input.parseStrict7 ACC_MEM_LO err >>= f)
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok r t) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      f (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr)
        (withFrame ctx (b.sPreCpi hCpi)) = .ok r t := by
  have valid : ValidSerializedInput (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) :=
    LinkedCpiAuto.validSerializedInput_of_mem_eq (s0 := serializeTxWithCpi c metas signers ix pid hCpi)
      rfl (hB.valid_input_withCpi pid hCpi)
  svm_peel_prefix run with valid
  have count : 7 ≤ metas.length := by simpa only [txAccSpecs_length] using h_count
  have nd (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup =
        false := by
    apply nonDup_of_marker_on_validInput valid
    obtain ⟨(_ | _ | _ | _ | _ | _ | _ | j), hj⟩ := i
    all_goals first | assumption | omega
  exact ⟨mkStrictBundle hB count nd, fun _ => rfl, run⟩
theorem vaultFlags {ctx : SvmState} (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {α : Type} {rest : SolanaM α} {r : α} {s : SvmState}
    (run : (do
      AccountView.requireSigner (b.slotPtr 2)
      AccountView.requireWritable (b.slotPtr 0)
      AccountView.requireWritable (b.slotPtr 1)
      rest) (withFrame ctx (b.sPreCpi hCpi)) = .ok r s) : b.key 2 ∈ signers ∧ metaIsWritable metas (b.key 0) = true ∧
      metaIsWritable metas (b.key 1) = true ∧ rest (withFrame ctx (b.sPreCpi hCpi)) = .ok r s := by
  svm_peel_named run as [sig, dex, state]
  have facts (i : Fin 7) := ConstructiveChainAuto.slotFacts b i.isLt (nd i)
  exact ⟨(facts 2).signer.mp sig, (facts 0).writable.mp dex, (facts 1).writable.mp state, run⟩
theorem amount_read (b : Slots c metas signers ix pid) (h : 9 ≤ UInt64.ofNat ix.size) :
    (b.sPreCpi hCpi).readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 :=
  (b.sPreCpi_readU64 hCpi _).trans (readIxU64_pre b (off := 1) (err := Err.invalidInstructionData) (by decide)
    ((bind_ok_iff ..).mpr ⟨(), b.sPre, require_succeeds _ _ _ (decide_eq_true h), rfl⟩)).2.2
theorem portfolioHeaderSlot {b : Slots c metas signers ix pid}
    (slot : StateSlot b 1 portfolioLayout.totalSize) : StateSlot b 1 PortfolioHeader.size :=
  ⟨slot.present, Nat.le_trans (by decide) slot.fits, (portfolioLayout.frame_of_spanValid slot.span).hdr_spanValid,
    slot.writable⟩
theorem checkedStateSlot {ctx : SvmState} {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState} {tail : Unit → SolanaM Unit}
    (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true) (hsz : 4 ≤ sz.toNat)
    (run : (checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err >>= tail)
      (withFrame ctx (b.sPreCpi hCpi)) = .ok () s) :
    StateSlot b i sz ∧ ((b.acct i).data.size = sz.toNat ∧ (b.acct i).owner = pid ∧
      byteArrayReadU32 (b.acct i).data 0 = magic) ∧ tail () (withFrame ctx (b.sPreCpi hCpi)) = .ok () s := by
  obtain ⟨⟨owner, len, magic⟩, next⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok run
  simp only [frameKey] at owner
  obtain ⟨a, ha, ho, hs, hm, hv⟩ := b.unpack_owned_magic_slot_of_agree
    (s := withFrame ctx (b.sPreCpi hCpi)) nd hsz (fun _ _ => rfl)
    (owner.trans ((b.sPreCpi_readPubkey hCpi _).trans b.lift_progId)) len magic
  obtain rfl := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
  exact ⟨⟨ha, Nat.le_of_eq hs.symm, hv, writable⟩, ⟨hs, ho, hm⟩, next⟩
theorem checkedTransfer {ctx : SvmState} {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    (sl : TransferSlots) (signer : b.key 2 ∈ signers) (distinct : sl.counterparty ≠ sl.vault)
    {left right err : Ptr} {tail : SolanaM Unit} {t : SvmState}
    (run : (do
      checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr sl.mint.val) (b.slotPtr sl.vault.val) (b.slotPtr 6)
      requireKeyNe left right err
      tail) (withFrame ctx (b.sPreCpi hCpi)) = .ok () t) :
    Authorization b sl ∧ tail (withFrame ctx (b.sPreCpi hCpi)) = .ok () t := by
  svm_symexec run using [checkDexVaultAndMint, checkTokenProg]
  have ht := ((kernel_checkToken_iff ..).mp hcheckTokenOr2022ProgWithErr).1
  simp only [accKey, frameKey] at ht hkey hkey_1 hkey_2 hkey_3
  have rd := readCpi (hCpi := hCpi) Dex.read b (b.dataPtr 0)
  have ownAt (i : Fin 7) (hnd : b.nonDup i = true) :
      readPubkey (b.sPreCpi hCpi) (AccountView.ownerPtr (b.slotPtr i.val)) = (b.acct i).owner :=
    (b.sPreCpi_readPubkey hCpi _).trans (ConstructiveChainAuto.slotFacts b i.isLt hnd).owner
  exact ⟨⟨signer, ht.imp (fun h => (keyAt b 6 (nd 6)).symm.trans h) (fun h => (keyAt b 6 (nd 6)).symm.trans h),
    (keyAt b sl.mint (nd sl.mint)).symm.trans (hkey.trans (congrArg Dex.quoteMint rd)),
    (keyAt b sl.vault (nd sl.vault)).symm.trans (hkey_1.trans (congrArg Dex.vaultPda rd)),
    (ownAt sl.mint (nd sl.mint)).symm.trans (hkey_2.trans (keyAt b 6 (nd 6))),
    (ownAt sl.vault (nd sl.vault)).symm.trans (hkey_3.trans (keyAt b 6 (nd 6))),
    b.key_ne distinct (nd sl.counterparty) (nd sl.vault)⟩, run⟩
theorem fieldStep {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
    (nd : b.nonDup i = true) (slot : StateSlot b i sz) {s post : SvmState}
    {act : SolanaM UInt64} {tail : UInt64 → SolanaM Unit} {read : SvmState → Prop}
    {word exactNat : UInt64 → Prop} {bound : Prop} (run : (act >>= tail) s = .ok () post)
    (spec : ∀ v t, act s = .ok v t → read t ∧ word v ∧ exactNat v ∧ bound ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) (fit : off.toNat + 8 ≤ sz.toNat := by decide) :
    ∃ v t, read t ∧ bound ∧ MemStackOr s t (TxCommitFrame.dirtyData b [i]) ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t ∧ act s = .ok v t ∧ tail v t = .ok () post := by
  obtain ⟨v, t, write, next⟩ := (bind_ok_iff ..).mp run
  obtain ⟨after, _, _, checked, raw⟩ := spec v t write
  exact ⟨v, t, after, checked, b.dirty_of_fieldWrite nd (by simp) slot.span slot.fits fit raw, raw, write, next⟩
theorem checkedAuthority {field signer : Ptr} {tail : SolanaM Unit} {s t : SvmState}
    (run : (do
      SolanaM.require (!(← pubkeyIsZero field)) PErr.unauthorized
      requireKeyEq signer field PErr.unauthorized
      tail) s = .ok () t) :
    readPubkey s field ≠ Pubkey.zero ∧ readPubkey s signer = readPubkey s field ∧ tail s = .ok () t := by
  obtain ⟨nonzero, next⟩ := SvmPeel.bind_require_ok (PeelFrameAuto.bind_pubkeyIsZero_ok run)
  exact ⟨of_decide_eq_false ((Bool.not_eq_true' _).mp nonzero), PeelFrameAuto.bind_requireKeyEq_ok next⟩
/-- A checked open leg agrees with the live market's funding index and oracle slot. -/
def LiveLeg (l : Leg) (m : Market) (slot : UInt64) : Prop := m.magic = MAGIC_MARKET ∧ l.bankruptMark = 0 ∧
  l.entryK = (if l.side == SIDE_LONG then m.kLong else m.kShort) ∧ (m.lastOracleSlot ≠ slot ∨ l.postOracle = 1)
/-- Programs built from pure reads, scratch-stack writes and arithmetic preserve runtime handler and privileges. -/
def RtMeta (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.callerSlotOrigDataLens = s.callerSlotOrigDataLens
theorem RtMeta.refl (s : SvmState) : RtMeta s s := ⟨rfl, rfl, rfl, rfl⟩
theorem RtMeta.trans {s t u : SvmState} (h : RtMeta s t) (g : RtMeta t u) : RtMeta s u :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, g.2.2.2.trans h.2.2.2⟩
def RtPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → RtMeta s s'
theorem RtPres.of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : RtPres m :=
  fun s a s' h => hp s a s' h ▸ RtMeta.refl _
theorem RtPres.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : RtPres m) (hf : ∀ a, RtPres (f a)) : RtPres (m >>= f) := fun s b s' h =>
  have ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  (hm s a s1 h1).trans (hf a s1 b s' h2)
theorem RtPres.md (a b denom : UInt64) : RtPres (LeanSVM.Math.mulDiv64 a b denom) := fun s q s' h =>
  (mulDiv64_state_eq a b denom q s s' h).elim (· ▸ RtMeta.refl _) (· ▸ ⟨rfl, rfl, rfl, rfl⟩)
private theorem liveLegRt (f lp m pid cur : Ptr) : RtPres (verifyLegFreshAgainstMkt f lp m pid cur true) := by
  unfold verifyLegFreshAgainstMkt effQtyCeil computeMarginWithAdlFloor computeMarginReq LeanSVM.Math.mulDiv64Ceil
  simp only [Bool.or_true, ↓reduceIte]
  repeat' with_reducible first
    | exact RtPres.of_pureM SvmPeel.PureOp.pureM
    | apply RtPres.bind
    | exact RtPres.md _ _ _
    | intro _
    | split
private structure FreshFrame (n : Nat) (s t : SvmState) : Prop where
  stack : StackStep s t n
  rt : RtMeta s t
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x
private theorem FreshFrame.refl (s : SvmState) (n : Nat) : FreshFrame n s s :=
  ⟨StackStep.refl s n, RtMeta.refl s, fun _ _ => rfl⟩
private theorem FreshFrame.trans {n m : Nat} {s t u : SvmState}
    (h : FreshFrame n s t) (g : FreshFrame m t u) : FreshFrame (n + m) s u :=
  ⟨h.stack.trans g.stack, h.rt.trans g.rt, fun x hx => (g.above x (Nat.le_trans h.stack.2 hx)).trans (h.above x hx)⟩
private theorem live_leg {f lp m pidPtr cur : Ptr} {s t : SvmState} (room : StackRoom s 40)
    (h : verifyLegFreshAgainstMkt f lp m pidPtr cur true s = .ok () t) :
    FreshFrame 40 s t ∧ accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur := by
  have guards := Percolator.Core.Kernels.Specs.verifyLegFreshAgainstMkt_spec f lp m pidPtr cur true s t h
  obtain ⟨bank, funding, oracle, _⟩ := guards.resolve_right fun bad => Bool.noConfusion bad.2.1
  have rt := liveLegRt f lp m pidPtr cur s () t h
  unfold verifyLegFreshAgainstMkt at h
  svm_symexec +split h using [effQtyCeil, Percolator.Core.Kernels.Specs.margin_frame]
  all_goals exact ⟨⟨hstack.mono (by decide), rt,
    fun x hx => hframe.mem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)⟩, hkey, hreq, hreq_1, bank, funding, oracle⟩
/-- Evidence that the checked market was obtained by searching the serialized trailing accounts. -/
def TrailLeg (s : SvmState) (lp pidPtr start count cur : Ptr) : Prop :=
  ∃ m, m ≠ 0 ∧ findMktInTrailLoop start (lp + LegOff.market) count s = .ok m s ∧
    accKey s m = (Leg.read s lp).market ∧ s.mem m = ABI.nonDupMarker ∧
    accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur
private theorem trail_leg {f lp ctx cur : Ptr} {s t : SvmState}
    (noArr : s.readU64 (ctx + 16) = 0) (room : StackRoom s 40)
    (h : verifyLegMktFresh f lp ctx cur true s = .ok () t) :
    FreshFrame 40 s t ∧ TrailLeg s lp (s.readU64 (ctx + 0)) (s.readU64 (ctx + 24)) (s.readU64 (ctx + 32)) cur := by
  unfold verifyLegMktFresh at h
  svm_symexec +split h using [FreshCtx.get_progId, FreshCtx.get_mktArr, FreshCtx.get_nArr,
    FreshCtx.get_trailStart, FreshCtx.get_trailCnt, AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback, live_leg]
  subst hs₁
  exact ⟨hverifyLegFreshAgainstMkt_1, mFound, hreq, hfindMktInTrailLoop, (hfindMktInTrailLoop_1 hreq).1,
    (hfindMktInTrailLoop_1 hreq).2, hverifyLegFreshAgainstMkt_2, hverifyLegFreshAgainstMkt_3,
    hverifyLegFreshAgainstMkt_4⟩
private theorem leg_kept {f : Ptr} {j : UInt64} {s t : SvmState} {n : Nat}
    (hf : SpanValid f portfolioLayout.totalSize) (hj : j.toNat < MAX_LEGS.toNat)
    (sp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : FreshFrame n s t) :
    Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j) := by
  have valid : SpanValid (legPtrAt f j) Leg.size :=
    portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid hf) hj
  exact Leg.read_eq_of_mem_agree valid fun x hx => (h.above x (Nat.le_trans sp (Nat.le_trans valid.1 hx.1))).symm
/-- Every active, nonflat slot supplies its own same-slot refresh and live market witness. -/
def SiblingsFresh (s : SvmState) (f pidPtr start count cur first : Ptr) : Prop :=
  ∀ j : UInt64, first ≤ j → j < MAX_LEGS →
    let lp := legPtrAt f j
    let leg := Leg.read s lp
    leg.active ≠ 0 → leg.side ≠ SIDE_FLAT →
      leg.lastRefreshSlot = cur ∧ leg.bankruptMark = 0 ∧ leg.cachedMm ≤ leg.lockedMm ∧
      ∃ checked : SvmState, Leg.read checked lp = leg ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → checked.mem x = s.mem x) ∧
        TrailLeg checked lp pidPtr start count cur
private theorem all_fresh {f ctx cur i : Ptr} {s s0 t : SvmState} {k : Nat} (pre : FreshFrame k s0 s)
    (hf : SpanValid f portfolioLayout.totalSize) (noArr : s.readU64 (ctx + 16) = 0)
    (hc0 : ctx ≠ 0) (hi : ctx.toNat + 40 < 2 ^ 64) (lo : (MAX_LEGS.toNat - i.toNat) * 40 ≤ s.stackSp.toNat)
    (top : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (ctxTop : s.stackSp.toNat ≤ ctx.toNat)
    (h : checkAllLegsFreshLoop f ctx cur i true s = .ok () t) :
    FreshFrame (k + (MAX_LEGS.toNat - i.toNat) * 40) s0 t ∧
      SiblingsFresh s0 f (s.readU64 (ctx + 0)) (s.readU64 (ctx + 24)) (s.readU64 (ctx + 32)) cur i := by
  by_cases stop : i ≥ MAX_LEGS
  · rw [checkAllLegsFreshLoop, dite_eq_left stop] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨pre.trans (.refl _ _), fun j hj hjl => (by svm_u64_arith : False).elim⟩
  have lt := UInt64.not_le.mp stop
  have top' := Nat.le_trans pre.stack.2 top
  have hin := UInt64.lt_iff_toNat_lt.mp lt
  have hn := LoopAuto.idx_succ_toNat lt
  rw [checkAllLegsFreshLoop, dite_eq_right stop] at h
  let l := Leg.read s (legPtrAt f i)
  obtain ⟨mid, frame, here, next⟩ : ∃ mid, FreshFrame 40 s mid ∧
      (l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧
        l.cachedMm ≤ l.lockedMm ∧
        TrailLeg s (legPtrAt f i) (s.readU64 (ctx + 0)) (s.readU64 (ctx + 24)) (s.readU64 (ctx + 32)) cur) ∧
      checkAllLegsFreshLoop f ctx cur (i + 1) true mid = .ok () t := by
    svm_symexec +split h using [trail_leg]
    all_goals first
      | exact ⟨s, .refl _ _, fun ha => absurd ha hc, h⟩
      | exact ⟨s, .refl _ _, fun _ hs => absurd hs hc_1, h⟩
      | exact ⟨_, hverifyLegMktFresh_1, fun _ _ => ⟨hreq, hreq_1.1, hreq_1.2, hverifyLegMktFresh_2⟩, h⟩
  have remaining := frame.stack.1
  have budget : k + 40 + (MAX_LEGS.toNat - (i + 1).toNat) * 40 = k + (MAX_LEGS.toNat - i.toNat) * 40 := by omega
  have rd (o : Ptr) (ho : o.toNat + 8 ≤ 40) : mid.readU64 (ctx + o) = s.readU64 (ctx + o) := by
    have ha := u64_add_toNat_noWrap (a := ctx) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      frame.above x (Nat.le_trans ctxTop (Nat.le_trans (by omega) hx.1))
  obtain ⟨tailFrame, tail⟩ := all_fresh (pre.trans frame) hf ((rd 16 (by decide)).trans noArr) hc0 hi (by omega)
    top (Nat.le_trans frame.stack.2 ctxTop) next
  rw [rd 0 (by decide), rd 24 (by decide), rd 32 (by decide)] at tail
  refine ⟨budget ▸ tailFrame, fun j hji hj => ?_⟩
  by_cases eq : j = i
  · subst j
    dsimp only
    rw [← leg_kept hf hin top pre]
    intro ha hs
    obtain ⟨slot, bank, locked, trail⟩ := here ha hs
    exact ⟨slot, bank, locked, s, rfl, fun x hx => pre.above x (Nat.le_trans (Nat.le_trans top (by decide)) hx), trail⟩
  exact tail j (by svm_u64_arith) hj
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by omega
private abbrev contextPtr : Ptr := STACK_MEM_HI - 80
private def contextState (s : SvmState) (pidPtr start count : Ptr) : SvmState :=
  ((((({ s with stackSp := contextPtr }).writeU64 (contextPtr + 0) pidPtr).writeU64
    (contextPtr + 8) 0).writeU64 (contextPtr + 16) 0).writeU64
      (contextPtr + 24) start).writeU64 (contextPtr + 32) count
private theorem frameSiblings (ctx s : SvmState) (f id a n cur j : Ptr) :
    SiblingsFresh (withFrame ctx s) f id a n cur j = SiblingsFresh s f id a n cur j := rfl
private theorem frameLeg (ctx s : SvmState) (p : Ptr) : Leg.read (withFrame ctx s) p = Leg.read s p := rfl

theorem withdraw_fresh (ctx : SvmState) {b : Slots c metas signers ix pid} {tail : SolanaM Unit} {start count : Ptr}
    {post : SvmState} (hf : SpanValid (b.dataPtr 1) portfolioLayout.totalSize)
    (h : (do
      let curSlot ← Percolator.Core.Kernels.getClockSlot
      let freshCtx ← stackAlloc FreshCtx.size
      FreshCtx.set_progId freshCtx b.progIdPtr
      FreshCtx.set_mktArr freshCtx 0
      FreshCtx.set_nArr freshCtx 0
      FreshCtx.set_trailStart freshCtx start
      FreshCtx.set_trailCnt freshCtx count
      checkAllLegsFreshLoop (b.dataPtr 1) freshCtx curSlot 0 true
      tail) (withFrame ctx (b.sPreCpi hCpi)) = .ok () post) :
    ∃ fresh, MemStackOr b.sPre fresh (TxCommitFrame.dirtyData b []) ∧
      (∀ j, j < MAX_LEGS → Leg.read fresh (legPtrAt (b.dataPtr 1) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 1) j)) ∧
      449 ≤ fresh.stackSp.toNat ∧ fresh.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      fresh.cpiHandler = hCpi ∧ fresh.callerProgramId = pubkeyToBytes pid ∧
      fresh.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      fresh.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ tail fresh = .ok () post := by
  obtain ⟨cur, clk, hClk, run⟩ := (bind_ok_iff ..).mp h
  have hReset := serializeTx_resets_runtime c metas signers ix pid
  have hSp0 : (withFrame ctx (b.sPreCpi hCpi)).stackSp = STACK_MEM_HI := hReset.1
  have top : (withFrame ctx (b.sPreCpi hCpi)).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_of_eq (congrArg _ hSp0)
  obtain ⟨tClk, hGet, hClkFr, hClkSp, _⟩ := SlotFrameAuto.getClockSlot_succeeds (withFrame ctx (b.sPreCpi hCpi))
    ⟨hSp0 ▸ by decide, top⟩ (hSp0 ▸ by decide)
  cases ((kernel_getClock_iff ..).mp hClk).symm.trans hGet
  have hClkSp' : clk.stackSp = STACK_MEM_HI - 40 := UInt64.toNat_inj.mp (hClkSp.trans (congrArg (·.toNat - 40) hSp0))
  obtain ⟨fc, _, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  obtain rfl : fc = contextPtr := hfc.trans (congrArg (· - _) hClkSp')
  iterate 5 svm_peel run
  obtain ⟨_, fresh, hFresh, next⟩ := (bind_ok_iff ..).mp run
  have sf : FreshFrame 80 (withFrame ctx (b.sPreCpi hCpi)) (contextState clk b.progIdPtr start count) := by
    refine ⟨⟨hSp0 ▸ (by decide : STACK_MEM_HI.toNat - 80 ≤ contextPtr.toNat),
      hSp0 ▸ (by decide : contextPtr.toNat ≤ STACK_MEM_HI.toNat)⟩,
      ⟨hClkFr.cpiEq, hClkFr.progEq, hClkFr.privEq,
        (show (contextState clk b.progIdPtr start count).callerSlotOrigDataLens = clk.callerSlotOrigDataLens from
          rfl).trans (let ⟨_, _, e⟩ := TypedToken2022Guard.getClockSlot_plain hGet
          e ▸ rfl)⟩, fun x hx => ?_⟩
    have kp (st : SvmState) (o v : Ptr) (ho : (contextPtr + o).toNat + 8 ≤ STACK_MEM_HI.toNat) :
        (st.writeU64 (contextPtr + o) v).mem x = st.mem x :=
      stackOnly_preserves_accMem (stackOnly_writeU64 v ho) (hSp0 ▸ hx)
    refine Eq.trans ?_ (hClkFr.memEq x (hSp0 ▸ hx) id)
    simp (disch := decide) only [contextState, kp]
  have ⟨ff, hfresh⟩ := all_fresh (i := 0) (ctx := contextPtr) sf hf (by
      simp (disch := first | decide | svm_disj) only [contextState, readU64_writeU64_same',
        readU64_writeU64_disjoint_span]) (by decide) (by decide)
    (show (MAX_LEGS.toNat - (0 : UInt64).toNat) * 40 ≤ contextPtr.toNat by decide)
    top (Nat.le_refl _) hFresh
  simp (disch := first | decide | svm_disj) only [contextState, readU64_writeU64_same',
    readU64_writeU64_disjoint_span] at hfresh
  exact ⟨fresh, fun x hx => ff.above x (Nat.le_of_not_gt fun hs => hx (Or.inl hs)),
    fun j hj => (leg_kept hf (UInt64.lt_iff_toNat_lt.mp hj) top ff).trans
      ((frameLeg _ _ _).trans (readCpi Leg.read b _)),
    Nat.le_trans (hSp0 ▸ by decide) ff.stack.1, ff.stack.2, ff.rt.1, ff.rt.2.1.trans hReset.2.2.2.2, ff.rt.2.2.1,
    ff.rt.2.2.2,
    (readCpi (fun s _ => SiblingsFresh s _ _ _ _ _ 0) b 0).mp ((frameSiblings _ _ _ _ _ _ _ _).mp hfresh), next⟩
theorem empty_frame_read {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i : Fin 7} {s t : SvmState}
    (h : MemStackOr s t (TxCommitFrame.dirtyData b [])) (hv : SpanValid (b.dataPtr i.val) codec.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  stackOnly_preserves_readStruct codec (h.weaken fun _ ⟨_, hi, _, _⟩ => List.not_mem_nil hi) hv
/-! ## General (native / delegated / any-state) SPL transfer layer -/
svm_struct VaultTokenFields where
  | mint : pubkey @ 0
  | wallet : pubkey @ 32
  | amount : u64 @ 64
  | delegateOpt : u32 @ 72
  | closeOpt : u32 @ 129
  | state : u8 @ 108
  | nativeOpt : u32 @ 109
/-- The SPL receipt together with its interpretation at the serialized account keys. -/
structure TokenEffectGen (b : Slots c metas signers ix pid)
    (src dst mint auth : Fin 7) (amount : UInt64) (s t : SvmState) : Prop where
  spl : SplTransferPostGen s t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val) amount
  srcLam : s.readU64 (b.slotPtr src.val + ABI.accLamportsOffset) = (b.acct src).lamports
  dstLam : s.readU64 (b.slotPtr dst.val + ABI.accLamportsOffset) = (b.acct dst).lamports
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcWritable : metaIsWritable metas (b.key src) = true
  dstWritable : metaIsWritable metas (b.key dst) = true
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  mintKey : accKey s (b.slotPtr mint.val) = b.key mint
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcRead : VaultTokenFields.read s (b.dataPtr src.val) = VaultTokenFields.readBytes (b.acct src).data
  dstRead : VaultTokenFields.read s (b.dataPtr dst.val) = VaultTokenFields.readBytes (b.acct dst).data
  distinct : accKey s (b.slotPtr src.val) ≠ accKey s (b.slotPtr dst.val)
  auth : (b.acct src).splOwner = b.key auth ∨ (b.acct src).splDelegateOpt = 1
private theorem xfer_core (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    {s t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (priv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges) (hsrc : src ∉ dirty) (hdst : dst ∉ dirty)
    {amount : UInt64} {h : VerifyCpiHandler} (hne : src ≠ dst)
    (post : SplTransferPostGen {s with cpiHandler := h} t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val)
      (b.slotPtr auth.val) amount) : TokenEffectGen b src dst mint auth amount s t := by
  have post : SplTransferPostGen s t _ _ _ _ amount := { post with effect := post.effect }
  obtain ⟨hSW, hDW, hSO, hDO, hSL, hDL, _, _, ms, md⟩ := post.pre
  have slotHdr i := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have side (i : Fin 7) (clean : i ∉ dirty) (len : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
      (mintEq : readPubkey s (b.dataPtr i.val) = accKey s (b.slotPtr mint.val)) : (b.acct i).data.size = 165 ∧
        VaultTokenFields.read s (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data ∧
        (b.acct i).splMint = b.key mint := by
    have sz := (AgaveAuto.readAccDataLen_of_dataFrame pre (nd i)).symm.trans (congrArg UInt64.toNat len)
    have fit : VaultTokenFields.size.toNat ≤ (b.acct i).data.size := sz ▸ by decide
    have inside := FrameAuto.slot_data_span (nd i) (Nat.le_trans fit (Nat.le_add_right _ _))
    have rd := (VaultTokenFields.read_eq_of_mem_agree (FrameAuto.slot_spanValid inside (nd i))
      (AgaveAuto.cleanSlot_unchanged pre inside (nd i) clean)).trans
      (VaultTokenFields.readBytes_eq_read_pre b (nd i) fit).symm
    exact ⟨sz, rd, (congrArg VaultTokenFields.mint rd).symm.trans
      (by simpa [VaultTokenFields.read] using mintEq.trans (slotHdr mint).1)⟩
  obtain ⟨szS, rS, mS⟩ := side src hsrc hSL ms
  obtain ⟨szD, rD, mD⟩ := side dst hdst hDL md
  have distinct := (slotHdr src).1 ▸ (slotHdr dst).1 ▸ b.key_ne hne (nd src) (nd dst)
  refine ⟨post, ExitViewAuto.slotLamports (nd src) pre, ExitViewAuto.slotLamports (nd dst) pre,
    szS, szD, (callerFlags b nd src priv).2.mp hSW, (callerFlags b nd dst priv).2.mp hDW,
    (slotHdr src).2.1.symm.trans hSO, (slotHdr dst).2.1.symm.trans hDO, (slotHdr mint).1, mS, mD, rS, rD, distinct, ?_⟩
  exact (post.distinct distinct).1.imp (fun h => (congrArg VaultTokenFields.wallet rS).symm.trans
    (h.trans (slotHdr auth).1)) ((congrArg VaultTokenFields.delegateOpt rS).symm.trans ·)
theorem TokenEffectGen.funding {b : Slots c metas signers ix pid}
    {src dst mint auth : Fin 7} {s t : SvmState} {amount : UInt64}
    (e : TokenEffectGen b src dst mint auth amount s t) (f : ExitViewAuto.TransferFunds c metas) :
    t.readU64 (b.slotPtr src.val + ABI.accLamportsOffset) ≠ 0 ∧
    t.readU64 (b.slotPtr dst.val + ABI.accLamportsOffset) ≠ 0 := by
  have hs := token_slot_present e.srcSize
  refine e.spl.funded e.distinct (e.srcLam.symm ▸ f.existing _ e.srcWritable _ hs)
    (e.dstLam.symm ▸ f.existing _ e.dstWritable _ (token_slot_present e.dstSize)) ?_
  intro native
  have flag : s.readU32 (b.dataPtr src.val + 109) = (b.acct src).splIsNative :=
    congrArg VaultTokenFields.nativeOpt e.srcRead
  have amt : splBalance s (b.slotPtr src.val) = (b.acct src).splAmount := congrArg VaultTokenFields.amount e.srcRead
  rw [amt, e.srcLam]
  exact UInt64.lt_iff_toNat_lt.mp (f.reserve _ e.srcWritable _ hs e.srcOwner e.srcSize (flag ▸ native))
private theorem unframe {fr s t : SvmState} {a b c d : AccountView} {amt : UInt64}
    (h : SplTransferPostGen (withFrame fr s) t a b c d amt) : SplTransferPostGen s t a b c d amt :=
  { h with effect := h.effect }
theorem transfer_effect_user {fr : SvmState} (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (htok : b.key 6 = splTokenProgId) (policy : CpiPolicyAgave pid hCpi) {amount : UInt64} {dec : UInt8}
    {t : SvmState} (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec (withFrame fr (b.sPreCpi hCpi)) = .ok () t) :
    TokenEffectGen b 3 5 4 2 amount b.sPre t := by
  have pre : MemStackOr b.sPre (withFrame fr (b.sPreCpi hCpi)) (TxCommitFrame.dirtyData b []) := fun _ _ => rfl
  have ctx := AgaveAuto.TransferContext.of_bundle ⟨6, 3, 4, 5, 2, nd 6, nd 3, nd 4, nd 5, nd 2, by decide, htok⟩ pre
  have post := spl_transfer_checked_postgen_spec (show CpiPolicyAgave (bytesToPubkey (pubkeyToBytes pid)) hCpi from
    (bytesToPubkey_pubkeyToBytes pid).symm ▸ policy) ⟨show 376 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
    (TransferGeometry.of_context ctx).1 (fun _ => ctx.disjoint) run
  exact xfer_core b nd (s := b.sPre) (h := hCpi) (dirty := []) (fun _ _ => rfl) rfl (by decide) (by decide)
    (by decide) (unframe post.1)
theorem transfer_effect_user_post (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (htok : b.key 6 = splTokenProgId) (policy : CpiPolicyAgave pid hCpi) {s t : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (hsrc : (3 : Fin 7) ∉ dirty) (hdst : (5 : Fin 7) ∉ dirty)
    (hCpiS : s.cpiHandler = hCpi) (hCaller : s.callerProgramId = pubkeyToBytes pid)
    (hPriv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSp : 376 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    {amount : UInt64} {dec : UInt8}
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec s = .ok () t) :
    TokenEffectGen b 3 5 4 2 amount s t := by
  have ctx := AgaveAuto.TransferContext.of_bundle ⟨6, 3, 4, 5, 2, nd 6, nd 3, nd 4, nd 5, nd 2, by decide, htok⟩ pre
  have post := spl_transfer_checked_postgen_spec
    (show CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler from by
      rwa [hCpiS, hCaller, bytesToPubkey_pubkeyToBytes]) hSp
    (TransferGeometry.of_context ctx).1 (fun _ => ctx.disjoint) run
  exact xfer_core b nd (h := s.cpiHandler) pre hPriv hsrc hdst (by decide) post.1

theorem transfer_effect_signed (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7} (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (hsrc : src ∉ dirty) (hdst : dst ∉ dirty) {lens : UInt64 → Option UInt64}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges lens s)
    {amount : UInt64} {dec : UInt8} {bump : UInt8}
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val)
      (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val)
      amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () t) :
    TokenEffectGen b src dst mint auth amount s t ∧ (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (AccountView.keyPtr (b.slotPtr 0))) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  obtain ⟨_, hCpiS, hCaller, hPriv, -, room⟩ := signer
  have ctx := AgaveAuto.TransferContext.of_bundle
    ⟨6, src, mint, dst, auth, nd 6, nd src, nd mint, nd dst, nd auth, hne, htok⟩ pre
  have info := b.slot_info (nd 0)
  have key := keyPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 7).val) (by omega)
  obtain ⟨post, _, priv, _⟩ := spl_transfer_checked_signed_postgen_spec
    (by rwa [hCpiS, hCaller, bytesToPubkey_pubkeyToBytes]) room
    (TransferGeometry.of_context ctx).1 (key ▸ Nat.le_trans info.1 (Nat.le_add_right _ 8)) (b.keyPtr_spanValid (nd 0)).2
    (fun _ => ctx.disjoint) run
  refine ⟨xfer_core b nd (h := s.cpiHandler) pre hPriv hsrc hdst hne post, fun hn => ?_⟩
  have hKey (j : Fin 7) := (b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd j))).1
  have go (j : Fin 7) (heq : accKey s (b.slotPtr j.val) = accKey s (b.slotPtr auth.val)) := Bool.eq_false_of_ne_true
    (mt (callerFlags b nd j hPriv).1.mp (((hKey j).symm.trans (heq.trans (hKey auth))) ▸ hn))
  exact hKey auth ▸ hCaller ▸ (priv.2.2 (by simpa using ⟨go src, go mint, go dst, go auth rfl⟩)).1
abbrev FrameGen (b : Slots c metas signers ix pid) (src dst : Fin 7) (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    t.mem x = s.mem x
private theorem mintMagic (a : ChainAcct) : a.splMint.w0.toUInt32 = byteArrayReadU32 a.data 0 := by
  change ((byteArrayReadU32 a.data 0).toUInt64 ||| ((byteArrayReadU32 a.data 4).toUInt64 <<< 32)).toUInt32 = _
  simp [← UInt32.toBitVec_inj, UInt64.toBitVec_toUInt32]
theorem tok_commit (b : Slots c metas signers ix pid) {i mint : Fin 7} (nd : b.nonDup i = true)
    {post t : SvmState} (hz : (b.acct i).data.size = 165) (hw : metaIsWritable metas (b.key i) = true)
    (live : t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0)
    (length : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (owner : accOwner t (b.slotPtr i.val) = (b.acct i).owner) (mintT : splMint t (b.slotPtr i.val) = b.key mint)
    (mintPre : (b.acct i).splMint = b.key mint) (wallet : splOwner t (b.slotPtr i.val) = (b.acct i).splOwner)
    (state : splState t (b.slotPtr i.val) = 1) (header : AccMemUnchanged post t (b.slotPtr i.val) 253) :
    ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧ a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧
      a'.splMint = b.key mint ∧ a'.splOwner = (b.acct i).splOwner ∧ a'.splState = 1 ∧
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0 ∧
      a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧ a'.splAmount = splBalance t (b.slotPtr i.val) ∧
      a'.splCloseAuthOpt = t.readU32 (b.dataPtr i.val + 129) ∧ a'.splIsNative = t.readU32 (b.dataPtr i.val + 109) ∧
      a'.lamports = t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) := by
  have valid := FrameAuto.slot_spanValid (slotPrefix (b := b) (i := i) (w := 253)) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans length
  have lam := header.readU64 (off := ABI.accLamportsOffset) valid (by decide)
  have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ (lam.symm ▸ live)
    ((header.readPubkey (off := ABI.accOwnerOffset) valid (by decide)).trans owner)
    ((congrArg UInt64.toNat len).trans hz.symm)
  have fit : VaultTokenFields.size.toNat ≤ (b.acct i).data.size := hz ▸ by decide
  have fields := (rd.readStruct (svm_codec VaultTokenFields) fit).trans (VaultTokenFields.read_eq_of_mem_agree
    (FrameAuto.slot_spanValid (FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)) nd)
    (header.subspan (off := ABI.accDataOffset) valid (by decide)).symm)
  have postMint := (congrArg VaultTokenFields.mint fields).trans mintT
  exact ⟨_, rd.lookup, rd.owner_eq, rd.data_size_eq.trans hz, postMint,
    (congrArg VaultTokenFields.wallet fields).trans wallet, (congrArg VaultTokenFields.state fields).trans state,
    (mintMagic _).symm.trans ((congrArg (·.w0.toUInt32) (postMint.trans mintPre.symm)).trans (mintMagic _)),
    congrArg (·.delegateOpt) fields, congrArg (·.amount) fields, congrArg (·.closeOpt) fields,
    congrArg (·.nativeOpt) fields, rd.lamports_eq_read.trans lam⟩
theorem eff_frame_slots {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} {s t : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b src dst mint auth amount s t) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x :=
  TxCommitFrame.transfer_slotFrame (nd src) (nd dst) eff.spl.frame
theorem frameGen_to_slots (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} {s t : SvmState} (frame : FrameGen b src dst s t) : FrameSlots b src dst s t := by
  intro x hlo hx
  simpa using TxCommitFrame.transfer_slotFrame (nd src) (nd dst) (sAfter := t)
    (sMid := {s with mem := fun y => if y = x then s.mem y else t.mem y})
    (fun y hy hn => by simpa using fun (e : y = x) => frame y hy (not_or.mpr ⟨e ▸ mt .inl hx, hn⟩)) x hlo (mt .inr hx)
theorem finalizeGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint auth : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post s t : SvmState}
    (funds : ExitViewAuto.TransferFunds c metas) (htok : b.key 6 = splTokenProgId)
    (eff : TokenEffectGen b src dst mint auth amount s t) (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (frame : FrameGen b src dst b.sPre post)
    (sameSrc : ∀ x, inSpanNat (b.slotPtr src.val) 253 x → post.mem x = t.mem x)
    (sameDst : ∀ x, inSpanNat (b.slotPtr dst.val) 253 x → post.mem x = t.mem x)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (preserve : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    VaultResult codec b src dst mint amount du au hCpi post := by
  have hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)) := hd ▸ preserve
  have dp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := Dex.readBytes_eq_read_pre b (nd 0) d.fits
  have frSlots := frameGen_to_slots b nd frame
  have rb (i : Fin 7) (hi : i.val ∈ [0, 1]) := core_readback_slots b nd frSlots (i := i)
    (fun h => hsrcN (h ▸ hi)) (fun h => hdstN (h ▸ hi))
  have rbD := rb 0 (by decide) d.writable (funds.existing _ d.writable _ d.present)
  have rbA := rb 1 (by decide) a.writable (funds.existing _ a.writable _ a.present)
  have hdr := rbD.readStruct (svm_codec Dex) d.fits
  obtain ⟨srcLive, dstLive⟩ := eff.funding funds
  obtain ⟨s', hsc, hso, hssz, hsm, hsw, hss, hsmg, hsd, hsa, hsx, ns, ls⟩ :=
    tok_commit b (nd src) eff.srcSize eff.srcWritable srcLive
    eff.spl.srcLen (eff.spl.srcOwner.trans eff.srcOwner.symm) (eff.spl.srcMint.trans eff.mintKey) eff.srcMintPre
    (eff.spl.srcOwnerKept.trans (congrArg VaultTokenFields.wallet eff.srcRead)) eff.spl.srcState sameSrc
  obtain ⟨d2, hdc2, hdo2, hdsz2, hdm, hdw, hds, hdmg, hdd, hda, hx, nt, lt⟩ :=
    tok_commit b (nd dst) eff.dstSize eff.dstWritable dstLive
    eff.spl.dstLen (eff.spl.dstOwner.trans eff.dstOwner.symm) (eff.spl.dstMint.trans eff.mintKey) eff.dstMintPre
    (eff.spl.dstOwnerKept.trans (congrArg VaultTokenFields.wallet eff.dstRead)) eff.spl.dstState sameDst
  obtain ⟨_, funded, noOverflow, debit, credit⟩ := eff.spl.effect.2.resolve_left (eff.distinct ∘ And.left)
  rw [show splBalance s (b.slotPtr src.val) = _ from congrArg VaultTokenFields.amount eff.srcRead] at funded debit
  rw [show splBalance s (b.slotPtr dst.val) = _ from congrArg VaultTokenFields.amount eff.dstRead] at noOverflow credit
  have creditWord : (splBalance b.sPre (b.slotPtr dst.val)).toNat + amount.toNat =
      (splBalance post (b.slotPtr dst.val)).toNat := by
    have fit : VaultTokenFields.size.toNat ≤ (b.acct dst).data.size := eff.dstSize ▸ by decide
    have pre := congrArg VaultTokenFields.amount (VaultTokenFields.readBytes_eq_read_pre b (nd dst) fit)
    have valid := FrameAuto.slot_spanValid (slotPrefix (b := b) (i := dst) (w := 253)) (nd dst)
    have after : AccMemUnchanged post t (b.slotPtr dst.val) 253 := sameDst
    have eq : splBalance post (b.slotPtr dst.val) = splBalance t (b.slotPtr dst.val) :=
      congrArg VaultTokenFields.amount (VaultTokenFields.read_eq_of_mem_agree
        (FrameAuto.slot_spanValid (FrameAuto.slot_data_span (nd dst) (Nat.le_add_right_of_le fit)) (nd dst))
        (after.subspan (off := ABI.accDataOffset) valid (by decide)).symm)
    rw [eq, credit, MathAuto.toNat_add_eq noOverflow]
    exact congrArg (fun x => x.toNat + amount.toNat) pre.symm
  have dexRead := hdr.trans (hd.trans (congrArg du dp.symm))
  have kept i hi := closeAuth_kept b (i := i) (nd src) (nd dst) (fun e => eff.distinct (e ▸ rfl)) hi eff.spl.frame
  have stRead := (rbA.readStruct codec a.fits).trans (ha.trans (congrArg au (a.readPre codec (nd 1)).symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) := (congrArg Conserves hdr).mpr (hc (dp ▸ hOld))
  refine ⟨?_, fun _ => ⟨hd, ha, hc, ⟨_, rbD.lookup, dexRead⟩, fun h => ⟨_, rbD.lookup, conRead h⟩,
    ⟨_, rbA.lookup, stRead⟩, ⟨s', hsc, funded, hsa.trans debit⟩, ⟨d2, hdc2, noOverflow, hda.trans credit⟩,
    fun k a h0 h1 hs ht => (other_slots b funds.existing frSlots h0 h1 hs ht).1 a⟩⟩
  refine ⟨Or.inl htok, frSlots, hd, ha, ⟨_, rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩,
    fun h => ⟨_, rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨_, rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    fun _ => ⟨frame, eff.srcSize, eff.dstSize, eff.srcOwner, eff.dstOwner, eff.srcMintPre, eff.dstMintPre,
      ⟨s', hsc, hso, hssz, hsm, hsw, hss, fun h0 => hsd.trans
        (eff.spl.srcNoDelegate ((congrArg VaultTokenFields.delegateOpt eff.srcRead).trans h0)),
        funded, hsa.trans debit, hsmg, hsx.trans ((kept _ (.inl rfl)).trans (congrArg (·.closeOpt) eff.srcRead))⟩,
      ⟨d2, hdc2, hdo2, hdsz2, hdm, hdw, hds,
        hdd.trans (eff.spl.dstDelegate.trans (congrArg VaultTokenFields.delegateOpt eff.dstRead)),
        noOverflow, hda.trans credit, hdmg, hx.trans ((kept _ (.inr rfl)).trans (congrArg (·.closeOpt) eff.dstRead))⟩,
      creditWord, ?_⟩,
    fun h22 => absurd (htok.symm.trans h22) (by decide), fun h22 => absurd (htok.symm.trans h22) (by decide),
    fun h22 => absurd (htok.symm.trans h22) (by decide), fun h22 => absurd (htok.symm.trans h22) (by decide),
    fun k old h0 h1 hs hd hk => ⟨old, (other_slots b funds.existing frSlots h0 h1 hs hd).1 old hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other_slots b funds.existing frSlots h0 h1 hs ht).2⟩
  intro dexSize stateSize
  apply NativeAccounting.of_transfers
  intro k z hz native
  obtain ⟨srcFlow, dstFlow⟩ := eff.spl.reserves eff.distinct
  by_cases hs : k = b.key src
  · subst k
    obtain rfl := Option.some.inj (hz.symm.trans hsc)
    exact ⟨_, token_slot_present eff.srcSize, srcFlow.readback eff.srcOwner eff.srcSize
      (congrArg VaultTokenFields.nativeOpt eff.srcRead) (congrArg VaultTokenFields.amount eff.srcRead)
      eff.srcLam ns hsa ls native⟩
  by_cases ht : k = b.key dst
  · subst k
    obtain rfl := Option.some.inj (hz.symm.trans hdc2)
    exact ⟨_, token_slot_present eff.dstSize, dstFlow.readback eff.dstOwner eff.dstSize
      (congrArg VaultTokenFields.nativeOpt eff.dstRead) (congrArg VaultTokenFields.amount eff.dstRead)
      eff.dstLam nt hda lt native⟩
  have outside {i : Fin 7} {a : ChainAcct} (lookup : (commitTx c metas signers post).accts (b.key i) = some a)
      (sz : a.data.size = (b.acct i).data.size) (ne : (b.acct i).data.size ≠ 165) : k ≠ b.key i := by
    rintro rfl
    exact ne (sz.symm.trans (Option.some.inj (lookup.symm.trans hz) ▸ native.2.1))
  have frame := other_slots b funds.existing frSlots (outside rbD.lookup rbD.data_size_eq dexSize)
    (outside rbA.lookup rbA.data_size_eq stateSize) hs ht
  cases old : c.accts k with
  | none => exact absurd ((frame.2 old z hz).2.symm.trans native.2.1) (by decide)
  | some a =>
    obtain rfl := Option.some.inj (hz.symm.trans (frame.1 a old))
    exact ⟨_, rfl, native, rfl⟩
theorem deposit_frame (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {t post : SvmState} {amount : UInt64} (eff : TokenEffectGen b 3 5 4 2 amount b.sPre t)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameGen b 3 5 b.sPre post ∧
      (∀ x, inSpanNat (b.slotPtr 3) 253 x → post.mem x = t.mem x) ∧
      (∀ x, inSpanNat (b.slotPtr 5) 253 x → post.mem x = t.mem x) := by
  have writes := SlotFrameAuto.writes_mono sub tail
  have clean (i : Fin 7) hc := (AgaveAuto.cleanSlot_unchanged writes (slotPrefix (i := i) (w := 253)) (nd i) hc).symm
  exact ⟨fun x hx h => (writes x fun h' => h (.inl (h'.resolve_left (Nat.not_lt.mpr (Nat.le_trans (by decide) hx)))))
    |>.trans (eff.spl.frame x hx (not_or.mp h).2), clean 3 (by decide), clean 5 (by decide)⟩
theorem withdraw_frame (b : Slots c metas signers ix pid) {src dst mint auth : Fin 7} {s post : SvmState}
    {amount : UInt64} (eff : TokenEffectGen b src dst mint auth amount s post)
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameGen b src dst b.sPre post := fun x hx h =>
  (eff.spl.frame x hx (not_or.mp h).2).trans (SlotFrameAuto.writes_mono sub pre x fun h' =>
    h (.inl (h'.resolve_left (Nat.not_lt.mpr (Nat.le_trans (by decide) hx)))))
theorem xfer_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {s t : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b src dst mint auth amount s t) (d : StateSlot b i codec.size)
    (hs : i ≠ src) (ht : i ≠ dst) : codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  xfer_slots_keeps_state codec nd (eff_frame_slots nd eff) d hs ht
theorem checkedAmount {ctx : SvmState} (b : Slots c metas signers ix pid) (len : 9 ≤ UInt64.ofNat ix.size)
    {tail : UInt64 → SolanaM Unit} {t : SvmState}
    (run : (do
      let amount ← loadU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) 1
      SolanaM.require (amount > 0) PErr.invalidParams
      tail amount) (withFrame ctx (b.sPreCpi hCpi)) = .ok () t) :
    0 < byteArrayReadU64 ix 1 ∧ tail (byteArrayReadU64 ix 1) (withFrame ctx (b.sPreCpi hCpi)) = .ok () t := by
  svm_peel_body run
  rw [frameWord, amount_read b len] at hreq run
  exact ⟨hreq, run⟩
theorem pre_gen {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {sz : UInt64} {magic : UInt32} (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hDex : (b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
      byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX)
    (hState : (b.acct 1).data.size = sz.toNat ∧ (b.acct 1).owner = pid ∧
      byteArrayReadU32 (b.acct 1).data 0 = magic) : PreGen codec b sz magic :=
  ⟨hDex.2.1, hDex.1, hDex.2.2, Dex.readBytes_eq_read_pre b (nd 0) d.fits,
    hState.2.1, hState.1, hState.2.2, a.readPre codec (nd 1), d.present, a.present⟩
abbrev MarketDepositFacts (b : Slots c metas signers ix pid) (post : UInt64 → Prop) : Prop :=
  let amount := byteArrayReadU64 ix 1
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
    (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧ post amount
abbrev MarketDepositGeneral (b : Slots c metas signers ix pid) (post : Prop) : Prop :=
  (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧ post
private abbrev MarketDebitFacts (b : Slots c metas signers ix pid) (slots : TransferSlots)
    (auth : Market → Pubkey) (bucket amount : Market → UInt64) (post : UInt64 → Prop) : Prop :=
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b slots ∧ m.dex = b.key 0 ∧ auth m ≠ Pubkey.zero ∧ auth m = b.key 2 ∧
    0 < amount m ∧ amount m ≤ bucket m ∧ post (amount m)
private abbrev MarketDebitGeneral (b : Slots c metas signers ix pid) (vault : Fin 7)
    (amount : UInt64) (post : Prop) : Prop := (b.key vault ∉ signers → ∃ bump : UInt8,
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key vault)) ∧
  amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
  PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧ post
structure MarketTransferSpecs (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (post : SvmState) (ctx : SvmState := .empty) : Prop where
  creditInsurance : handleDepositInsurance ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
        MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
          (fun m => {m with insurance := m.insurance + amount}) hCpi post ∧
          (Market.readBytes (b.acct 1).data).insurance.toNat + amount.toNat < 2 ^ 64 ∧
          (Dex.readBytes (b.acct 0).data).vaultBalance.toNat + amount.toNat < 2 ^ 64)
  creditBuffer : handleDepositBuffer ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
        MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
          (fun m => {m with buffer := m.buffer + amount}) hCpi post ∧
          (Market.readBytes (b.acct 1).data).buffer.toNat + amount.toNat < 2 ^ 64 ∧
          (Dex.readBytes (b.acct 0).data).vaultBalance.toNat + amount.toNat < 2 ^ 64)
  insurance : handleWithdrawInsurance ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDebitFacts b vaultSlots Market.insuranceAuth Market.insurance
          (fun _ => byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
          (fun m => {m with insurance := m.insurance - amount}) hCpi post)
  buffer : handleWithdrawBuffer ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post →
      ∃ b : Slots c metas signers ix pid,
        MarketDebitFacts b vaultSlots Market.bufferAuth Market.buffer (fun _ => byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
          (fun m => {m with buffer := m.buffer - amount}) hCpi post)
  reward : handleClaimReward ACC_MEM_LO
      (withFrame ctx (serializeTxWithCpi c metas signers ix pid hCpi)) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
          (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 4 amount (VaultResult (svm_codec Market) b 4 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
          (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) hCpi post)
end Percolator.Verify.AbstractVaultSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSpecs."
