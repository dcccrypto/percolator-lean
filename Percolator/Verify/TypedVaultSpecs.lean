import Percolator.Verify.TypedToken2022Vault
import Percolator.Verify.TypedKernelSpecs
import Percolator.Verify.TypedTradeAndLiqSpecs
import Percolator.Layout
import LeanSVM.Verify
import LeanSVM.Verify.Token2022Specs
import Percolator.Core.VaultOps
namespace Percolator.Verify.TypedVaultSpecs
open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedToken2022Vault
export Percolator.Verify.TypedToken2022Vault (Conserves TransferSlots vaultSlots rewardSlots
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
private theorem peel_vault_prefix {α : Type}
    {f : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr → SolanaM α} {r : α} {t : SvmState}
    (hB : AgaveTxBounds c metas signers ix) {err : UInt64}
    (run : (Input.parseStrict7 ACC_MEM_LO err >>= f) (serializeTxWithCpi c metas signers ix pid hCpi) = .ok r t) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      f (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr) (b.sPreCpi hCpi) = .ok r t := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := hB.valid_input_withCpi pid hCpi
  svm_peel_prefix run with valid
  have count : 7 ≤ metas.length := by simpa only [txAccSpecs_length] using h_count
  have nd (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup =
        false := by
    apply nonDup_of_marker_on_validInput valid
    obtain ⟨(_ | _ | _ | _ | _ | _ | _ | j), hj⟩ := i
    all_goals first | assumption | omega
  exact ⟨mkStrictBundle hB count nd, fun _ => rfl, run⟩
private theorem vaultFlags (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {α : Type} {rest : SolanaM α} {r : α} {s : SvmState}
    (run : (do
      AccountView.requireSigner (b.slotPtr 2)
      AccountView.requireWritable (b.slotPtr 0)
      AccountView.requireWritable (b.slotPtr 1)
      rest) (b.sPreCpi hCpi) = .ok r s) : b.key 2 ∈ signers ∧ metaIsWritable metas (b.key 0) = true ∧
      metaIsWritable metas (b.key 1) = true ∧ rest (b.sPreCpi hCpi) = .ok r s := by
  svm_peel_named run as [sig, dex, state]
  have facts (i : Fin 7) := ConstructiveChainAuto.slotFacts b i.isLt (nd i)
  exact ⟨(facts 2).signer.mp sig, (facts 0).writable.mp dex, (facts 1).writable.mp state, run⟩
private theorem amount_read (b : Slots c metas signers ix pid) (h : 9 ≤ UInt64.ofNat ix.size) :
    (b.sPreCpi hCpi).readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 :=
  (b.sPreCpi_readU64 hCpi _).trans (readIxU64_pre b (off := 1) (err := Err.invalidInstructionData) (by decide)
    ((bind_ok_iff ..).mpr ⟨(), b.sPre, require_succeeds _ _ _ (decide_eq_true h), rfl⟩)).2.2
private theorem portfolioHeaderSlot {b : Slots c metas signers ix pid}
    (slot : StateSlot b 1 portfolioLayout.totalSize) : StateSlot b 1 PortfolioHeader.size :=
  ⟨slot.present, Nat.le_trans (by decide) slot.fits, (portfolioLayout.frame_of_spanValid slot.span).hdr_spanValid,
    slot.writable⟩
private theorem checkedStateSlot {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState} {tail : Unit → SolanaM Unit}
    (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true) (hsz : 4 ≤ sz.toNat)
    (run : (checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err >>= tail) (b.sPreCpi hCpi) = .ok () s) :
    StateSlot b i sz ∧ ((b.acct i).data.size = sz.toNat ∧ (b.acct i).owner = pid ∧
      byteArrayReadU32 (b.acct i).data 0 = magic) ∧ tail () (b.sPreCpi hCpi) = .ok () s := by
  obtain ⟨⟨owner, len, magic⟩, next⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok run
  obtain ⟨a, ha, ho, hs, hm, hv⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) nd hsz (fun _ _ => rfl)
    (owner.trans ((b.sPreCpi_readPubkey hCpi _).trans b.lift_progId)) len magic
  obtain rfl := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
  exact ⟨⟨ha, Nat.le_of_eq hs.symm, hv, writable⟩, ⟨hs, ho, hm⟩, next⟩
private theorem checkedTransfer {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    (sl : TransferSlots) (signer : b.key 2 ∈ signers) (distinct : sl.counterparty ≠ sl.vault)
    {left right err : Ptr} {tail : SolanaM Unit} {t : SvmState}
    (run : (do
      checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr sl.mint.val) (b.slotPtr sl.vault.val) (b.slotPtr 6)
      requireKeyNe left right err
      tail) (b.sPreCpi hCpi) = .ok () t) :
    Authorization b sl ∧ tail (b.sPreCpi hCpi) = .ok () t := by
  obtain ⟨⟨⟩, _, checked, next⟩ := (bind_ok_iff ..).mp run
  unfold checkDexVaultAndMint at checked
  iterate 3 svm_peel checked
  obtain ⟨⟨⟩, _, tok, tailK⟩ := (bind_ok_iff ..).mp checked
  obtain ⟨ht, rfl⟩ := (kernel_checkToken_iff ..).mp tok
  obtain ⟨hm, tailK⟩ := PeelFrameAuto.bind_requireKeyEq_ok tailK
  obtain ⟨hv, tailK⟩ := PeelFrameAuto.bind_requireKeyEq_ok tailK
  obtain ⟨hmOwn, tailK⟩ := PeelFrameAuto.bind_requireKeyEq_ok tailK
  obtain ⟨hvOwn, rfl⟩ := (requireKeyEq_ok_iff ..).mp tailK
  have rd := readCpi (hCpi := hCpi) Dex.read b (b.dataPtr 0)
  have ownAt (i : Fin 7) (hnd : b.nonDup i = true) :
      readPubkey (b.sPreCpi hCpi) (AccountView.ownerPtr (b.slotPtr i.val)) = (b.acct i).owner :=
    (b.sPreCpi_readPubkey hCpi _).trans (ConstructiveChainAuto.slotFacts b i.isLt hnd).owner
  exact ⟨⟨signer, ht.imp (fun h => (keyAt b 6 (nd 6)).symm.trans h) (fun h => (keyAt b 6 (nd 6)).symm.trans h),
    (keyAt b sl.mint (nd sl.mint)).symm.trans (hm.trans (congrArg Dex.quoteMint rd)),
    (keyAt b sl.vault (nd sl.vault)).symm.trans (hv.trans (congrArg Dex.vaultPda rd)),
    (ownAt sl.mint (nd sl.mint)).symm.trans (hmOwn.trans (keyAt b 6 (nd 6))),
    (ownAt sl.vault (nd sl.vault)).symm.trans (hvOwn.trans (keyAt b 6 (nd 6))),
    b.key_ne distinct (nd sl.counterparty) (nd sl.vault)⟩, (PeelFrameAuto.bind_requireKeyNe_ok next).2⟩
private theorem fieldStep {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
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
private theorem checkedAuthority {field signer : Ptr} {tail : SolanaM Unit} {s t : SvmState}
    (run : (do
      SolanaM.require (!(← pubkeyIsZero field)) PErr.unauthorized
      requireKeyEq signer field PErr.unauthorized
      tail) s = .ok () t) :
    readPubkey s field ≠ Pubkey.zero ∧ readPubkey s signer = readPubkey s field ∧ tail s = .ok () t := by
  obtain ⟨nonzero, next⟩ := SvmPeel.bind_require_ok (PeelFrameAuto.bind_pubkeyIsZero_ok run)
  exact ⟨of_decide_eq_false ((Bool.not_eq_true' _).mp nonzero), PeelFrameAuto.bind_requireKeyEq_ok next⟩
/-- Programs built from pure reads, scratch-stack writes and arithmetic preserve runtime handler and privileges. -/
private def RtPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' →
    s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges
private theorem RtPres.of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : RtPres m :=
  fun s a s' h => hp s a s' h ▸ ⟨rfl, rfl, rfl⟩
private theorem RtPres.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : RtPres m) (hf : ∀ a, RtPres (f a)) : RtPres (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  have ⟨c1, p1, q1⟩ := hm s a s1 h1
  have ⟨c2, p2, q2⟩ := hf a s1 b s' h2
  exact ⟨c2.trans c1, p2.trans p1, q2.trans q1⟩
private theorem RtPres.ite {α : Type} (p : Prop) [Decidable p] {a b : SolanaM α}
    (ha : RtPres a) (hb : RtPres b) : RtPres (if p then a else b) := by
  split
  · exact ha
  · exact hb
private theorem RtPres.cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : RtPres t) (he : RtPres e) : RtPres (if b then t else e) := by
  cases b
  · exact he
  · exact ht
private theorem RtPres.mdc (a b denom : UInt64) : RtPres (LeanSVM.Math.mulDiv64Ceil a b denom) := by
  intro s q s' h
  have ⟨_, _, _, _, _, _, hCal, hCpi⟩ := MathSpecs.mulDiv64Ceil_preservesMeta a b denom s q s' h
  refine ⟨hCpi, hCal, ?_⟩
  unfold LeanSVM.Math.mulDiv64Ceil at h
  by_cases hd : (denom != 0) = true
  · simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.require, hd, ↓reduceIte, SolanaM.pure] at h
    by_cases hz : (a == 0 || b == 0) = true
    · simp only [hz, ↓reduceIte] at h
      cases h
      rfl
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
      unfold SolanaM.bind at h
      cases hmd : LeanSVM.Math.mulDiv64 a b denom s with
      | err c st =>
        rw [hmd] at h
        cases h
      | ok q0 s1 =>
        rw [hmd] at h
        dsimp only at h
        have e1 : s1.callerSlotPrivileges = s.callerSlotPrivileges := by
          rcases mulDiv64_state_eq a b denom q0 s s1 hmd with rfl | rfl
          all_goals rfl
        have e2 : s'.callerSlotPrivileges = s1.callerSlotPrivileges := by
          split at h
          all_goals
            split at h
            · cases h
              rfl
            · rw [PureM.checkedAdd64 q0 1 s1 q s' h]
        exact e2.trans e1
  · simp only [Bind.bind, SolanaM.bind, SolanaM.require, hd, Bool.false_eq_true, ↓reduceIte, SolanaM.fail] at h
    cases h
private theorem liveLegRt (f lp m pid cur : Ptr) : RtPres (verifyLegFreshAgainstMkt f lp m pid cur true) := by
  unfold verifyLegFreshAgainstMkt effQtyCeil computeMarginWithAdlFloor computeMarginReq
  simp only [Bool.or_true, ↓reduceIte]
  repeat' with_reducible first
    | exact RtPres.of_pureM SvmPeel.PureOp.pureM
    | apply RtPres.bind
    | apply RtPres.ite
    | apply RtPres.cond
    | exact RtPres.mdc _ _ _
    | intro _
private structure FreshFrame (n : Nat) (s t : SvmState) : Prop where
  stack : StackStep s t n
  cpi : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  priv : t.callerSlotPrivileges = s.callerSlotPrivileges
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x
private theorem FreshFrame.refl (s : SvmState) (n : Nat) : FreshFrame n s s :=
  ⟨StackStep.refl s n, rfl, rfl, rfl, fun _ _ => rfl⟩
private theorem FreshFrame.trans {n m : Nat} {s t u : SvmState}
    (h : FreshFrame n s t) (g : FreshFrame m t u) : FreshFrame (n + m) s u :=
  ⟨h.stack.trans g.stack, g.cpi.trans h.cpi, g.caller.trans h.caller,
    g.priv.trans h.priv, fun x hx => (g.above x (Nat.le_trans h.stack.2 hx)).trans (h.above x hx)⟩
/-- A checked open leg agrees with the live market's funding index and oracle slot, and an ACTIVE market's price is
no older than `maxStaleness`. -/
def LiveLeg (l : Leg) (m : Market) (slot : UInt64) : Prop := m.magic = MAGIC_MARKET ∧ l.bankruptMark = 0 ∧
  l.entryK = (if l.side == SIDE_LONG then m.kLong else m.kShort) ∧ (m.lastOracleSlot ≠ slot ∨ l.postOracle = 1) ∧
  Percolator.Core.Kernels.Specs.YoungPrice m slot
private theorem live_leg {f lp m pidPtr cur : Ptr} {s t : SvmState} (room : StackRoom s 40)
    (h : verifyLegFreshAgainstMkt f lp m pidPtr cur true s = .ok () t) :
    FreshFrame 40 s t ∧ accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur := by
  have guards := Percolator.Core.Kernels.Specs.verifyLegFreshAgainstMkt_spec f lp m pidPtr cur true s t h
  obtain ⟨bank, funding, oracle, young, _⟩ := guards.resolve_right fun bad => Bool.noConfusion bad.2.1
  obtain ⟨cpi, caller, priv⟩ := liveLegRt f lp m pidPtr cur s () t h
  unfold verifyLegFreshAgainstMkt at h
  svm_symexec +split h using [effQtyCeil, Percolator.Core.Kernels.Specs.margin_frame]
  all_goals exact ⟨⟨hstack.mono (by decide), cpi, caller, priv,
    fun x hx => hframe.mem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)⟩, hkey, hreq, hreq_1, bank, funding, oracle, young rfl⟩
private structure TrailContext (s : SvmState) (ctx pidPtr start count : Ptr) : Prop where
  owner : s.readU64 (ctx + 0) = pidPtr
  noArray : s.readU64 (ctx + 16) = 0
  start : s.readU64 (ctx + 24) = start
  count : s.readU64 (ctx + 32) = count
private theorem TrailContext.keep {s t : SvmState} {ctx p start count : Ptr} {n : Nat}
    (h : TrailContext s ctx p start count) (f : FreshFrame n s t)
    (lo : s.stackSp.toNat ≤ ctx.toNat) (hi : ctx.toNat + 40 < 2 ^ 64) : TrailContext t ctx p start count := by
  have rd (o : Ptr) (ho : o.toNat + 8 ≤ 40) : t.readU64 (ctx + o) = s.readU64 (ctx + o) := by
    have ha := u64_add_toNat_noWrap (a := ctx) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => f.above x (Nat.le_trans lo (Nat.le_trans (by omega) hx.1))
  exact ⟨(rd 0 (by decide)).trans h.owner, (rd 16 (by decide)).trans h.noArray,
    (rd 24 (by decide)).trans h.start, (rd 32 (by decide)).trans h.count⟩
/-- Evidence that the checked market was obtained by searching the serialized trailing accounts. -/
def TrailLeg (s : SvmState) (lp pidPtr start count cur : Ptr) : Prop :=
  ∃ m, m ≠ 0 ∧ findMktInTrailLoop start (lp + LegOff.market) count s = .ok m s ∧
    accKey s m = (Leg.read s lp).market ∧ s.mem m = ABI.nonDupMarker ∧
    accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur
private theorem trail_leg {f lp ctx pidPtr start count cur : Ptr} {s t : SvmState}
    (hc : TrailContext s ctx pidPtr start count) (room : StackRoom s 40)
    (h : verifyLegMktFresh f lp ctx cur true s = .ok () t) :
    FreshFrame 40 s t ∧ TrailLeg s lp pidPtr start count cur := by
  unfold verifyLegMktFresh FreshCtx.get_progId FreshCtx.get_mktArr FreshCtx.get_nArr
    FreshCtx.get_trailStart FreshCtx.get_trailCnt at h
  svm_peel_all h
  rw [hc.noArray, hc.start, hc.count, hc.owner] at h
  replace h := LeanSVM.Verify.bind_pure_ok h
  by_cases hn : 0 < count
  · simp only [hn, ↓reduceIte] at h
    obtain ⟨m, _, hfind, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hnon, tail⟩ := SvmPeel.bind_require_ok h
    have hne := bne_iff_ne.mp hnon
    obtain ⟨rfl, found⟩ := TypedTradeAndLiqSpecs.findMktInTrailLoop_readback hfind
    obtain ⟨hk, hnd⟩ := found hne
    obtain ⟨hf, ho, hs, hl⟩ := live_leg room tail
    exact ⟨hf, m, hne, hfind, hk, hnd, ho, hs, hl⟩
  · simp only [hn, ↓reduceIte] at h
    exact absurd (SvmPeel.bind_require_ok (LeanSVM.Verify.bind_pure_ok h)).1 (by decide)
private theorem leg_kept {f : Ptr} {j : UInt64} {s t : SvmState} {n : Nat}
    (hf : SpanValid f portfolioLayout.totalSize) (hj : j.toNat < MAX_LEGS.toNat)
    (sp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : FreshFrame n s t) :
    Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j) := by
  have frame : MemStackOr s t (fun _ => False) :=
    fun x hx => h.above x (Nat.le_trans sp (Nat.le_of_not_gt fun small => hx (Or.inl small)))
  have ptr : legLayout.elemPtr f j.toNat = legPtrAt f j := by
    rw [legLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat]
    rfl
  simpa only [ptr] using legLens.readElem_eq_of_memStackOr_empty (base := f) (j := j.toNat) hf hj frame
/-- Every active, nonflat slot supplies its own same-slot refresh and live market witness. -/
def SiblingsFresh (s : SvmState) (f pidPtr start count cur first : Ptr) : Prop :=
  ∀ j : UInt64, first ≤ j → j < MAX_LEGS →
    let lp := legPtrAt f j
    let leg := Leg.read s lp
    leg.active ≠ 0 → leg.side ≠ SIDE_FLAT →
      leg.lastRefreshSlot = cur ∧ leg.bankruptMark = 0 ∧ leg.cachedMm ≤ leg.lockedMm ∧
      ∃ checked : SvmState, Leg.read checked lp = leg ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → checked.mem x = s.mem x) ∧
        TrailLeg checked lp pidPtr start count cur
private theorem SiblingsFresh.of_agree {s t : SvmState} {f pidPtr start count cur i : Ptr}
    (fresh : SiblingsFresh t f pidPtr start count cur i)
    (legs : ∀ j, j < MAX_LEGS → Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j))
    (above : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → t.mem x = s.mem x) :
    SiblingsFresh s f pidPtr start count cur i := by
  intro j hij hj
  dsimp only
  rw [← legs j hj]
  intro active side
  obtain ⟨slot, bank, lock, checked, read, mem, trail⟩ := fresh j hij hj active side
  exact ⟨slot, bank, lock, checked, read, fun x hx => (mem x hx).trans (above x hx), trail⟩
private theorem all_fresh {f ctx pidPtr start count cur i : Ptr} {s t : SvmState}
    (hf : SpanValid f portfolioLayout.totalSize) (hc : TrailContext s ctx pidPtr start count)
    (hc0 : ctx ≠ 0) (hi : ctx.toNat + 40 < 2 ^ 64) (lo : (MAX_LEGS.toNat - i.toNat) * 40 ≤ s.stackSp.toNat)
    (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (ctxTop : s.stackSp.toNat ≤ ctx.toNat)
    (h : checkAllLegsFreshLoop f ctx cur i true s = .ok () t) :
    FreshFrame ((MAX_LEGS.toNat - i.toNat) * 40) s t ∧ SiblingsFresh s f pidPtr start count cur i := by
  by_cases stop : i ≥ MAX_LEGS
  · rw [checkAllLegsFreshLoop, dite_eq_left stop] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨.refl _ _, fun j hj hjl => (by u64_arith : False).elim⟩
  have lt := UInt64.not_le.mp stop
  have hin := UInt64.lt_iff_toNat_lt.mp lt
  have hn := LoopAuto.idx_succ_toNat lt
  rw [checkAllLegsFreshLoop, dite_eq_right stop] at h
  let l := Leg.read s (legPtrAt f i)
  have step : ∃ mid, FreshFrame 40 s mid ∧
      (l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧
        l.cachedMm ≤ l.lockedMm ∧ TrailLeg s (legPtrAt f i) pidPtr start count cur) ∧
      checkAllLegsFreshLoop f ctx cur (i + 1) true mid = .ok () t := by
    svm_peel_body h
    by_cases active : (Leg.read s (legPtrAt f i)).active = 0
    · simp only [active, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨s, .refl _ _, fun ha => (ha active).elim, h⟩
    simp only [bne_iff_ne.mpr active, ↓reduceIte] at h
    svm_peel_body h
    by_cases flat : (Leg.read s (legPtrAt f i)).side = SIDE_FLAT
    · simp only [flat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨s, .refl _ _, fun _ hs => (hs flat).elim, h⟩
    simp only [bne_iff_ne.mpr flat, bne_iff_ne.mpr hc0, ↓reduceIte] at h
    svm_peel_body h
    obtain ⟨⟨⟩, mid, check, next⟩ := (bind_ok_iff ..).mp h
    obtain ⟨frame, trail⟩ := trail_leg hc ⟨by omega, top⟩ check
    obtain ⟨bank, locked⟩ := Bool.and_eq_true_iff.mp hreq_1
    exact ⟨mid, frame, fun _ _ => ⟨hreq, beq_iff_eq.mp bank, of_decide_eq_true locked, trail⟩, next⟩
  obtain ⟨mid, frame, here, next⟩ := step
  have remaining := frame.stack.1
  have budget : 40 + (MAX_LEGS.toNat - (i + 1).toNat) * 40 = (MAX_LEGS.toNat - i.toNat) * 40 := by omega
  obtain ⟨tailFrame, tail⟩ := all_fresh hf (hc.keep frame ctxTop hi) hc0 hi (by omega)
    (Nat.le_trans frame.stack.2 top) (Nat.le_trans frame.stack.2 ctxTop) next
  refine ⟨budget ▸ frame.trans tailFrame, fun j hji hj ha hs => ?_⟩
  by_cases eq : j = i
  · subst j
    obtain ⟨slot, bank, locked, trail⟩ := here ha hs
    exact ⟨slot, bank, locked, s, rfl, fun _ _ => rfl, trail⟩
  exact (tail.of_agree (fun _ hj => leg_kept hf (UInt64.lt_iff_toNat_lt.mp hj) top frame)
    fun _ hx => frame.above _ (Nat.le_trans (Nat.le_trans top (by decide)) hx)) j (by u64_arith) hj ha hs
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by omega
private abbrev contextPtr : Ptr := STACK_MEM_HI - 80
private def contextState (s : SvmState) (pidPtr start count : Ptr) : SvmState :=
  ((((({ s with stackSp := contextPtr }).writeU64 (contextPtr + 0) pidPtr).writeU64
    (contextPtr + 8) 0).writeU64 (contextPtr + 16) 0).writeU64
      (contextPtr + 24) start).writeU64 (contextPtr + 32) count
private theorem context_words (s : SvmState) (pidPtr start count : Ptr) :
    TrailContext (contextState s pidPtr start count) contextPtr pidPtr start count := by
  constructor
  all_goals
    dsimp only [contextState]
    simp (disch := first | decide | svm_disj) only [readU64_writeU64_same', readU64_writeU64_disjoint_span]
private theorem withdraw_fresh {b : Slots c metas signers ix pid} {tail : SolanaM Unit} {start count : Ptr}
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
      tail) (b.sPreCpi hCpi) = .ok () post) : ∃ fresh, MemStackOr b.sPre fresh (TxCommitFrame.dirtyData b []) ∧
      (∀ j, j < MAX_LEGS → Leg.read fresh (legPtrAt (b.dataPtr 1) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 1) j)) ∧
      449 ≤ fresh.stackSp.toNat ∧ fresh.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      fresh.cpiHandler = hCpi ∧ fresh.callerProgramId = pubkeyToBytes pid ∧
      fresh.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ tail fresh = .ok () post := by
  obtain ⟨cur, clk, hClk, run⟩ := (bind_ok_iff ..).mp h
  have hKc := (kernel_getClock_iff ..).mp hClk
  have hReset := serializeTx_resets_runtime c metas signers ix pid
  have hSp0 : (b.sPreCpi hCpi).stackSp = STACK_MEM_HI := hReset.1
  obtain ⟨tClk, hGet, hClkFr, hClkSp, _⟩ := SlotFrameAuto.getClockSlot_succeeds (b.sPreCpi hCpi)
    (by rw [StackRoom, hSp0]
        decide)
    (by rw [hSp0]
        decide)
  obtain ⟨rfl, rfl⟩ : cur = (b.sPreCpi hCpi).slot ∧ clk = tClk := by
    cases hKc.symm.trans hGet
    exact ⟨rfl, rfl⟩
  have hClkSp' : clk.stackSp = STACK_MEM_HI - 40 := UInt64.toNat_inj.mp (by
    rw [hClkSp, hSp0]
    decide)
  obtain ⟨fc, _, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  obtain rfl : fc = contextPtr := by
    rw [hfc, hClkSp']
    rfl
  iterate 5 svm_peel run
  obtain ⟨_, fresh, hFresh, next⟩ := (bind_ok_iff ..).mp run
  have ⟨ff, hfresh⟩ := all_fresh (i := 0) hf (context_words clk b.progIdPtr start count) (by decide) (by decide)
    (show (MAX_LEGS.toNat - (0 : UInt64).toNat) * 40 ≤ contextPtr.toNat by decide)
    (show contextPtr.toNat ≤ STACK_MEM_HI.toNat by decide) (Nat.le_refl _) hFresh
  have keep {st : SvmState} (o v x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat)
      (ho : (contextPtr + o).toNat + 8 ≤ STACK_MEM_HI.toNat) :
      (st.writeU64 (contextPtr + o) v).mem x = st.mem x := stackOnly_preserves_accMem (stackOnly_writeU64 v ho) hx
  have hStCtx : (contextState clk b.progIdPtr start count).stackSp = contextPtr := rfl
  have sf : FreshFrame 80 (b.sPreCpi hCpi) (contextState clk b.progIdPtr start count) := by
    refine ⟨⟨?_, ?_⟩, hClkFr.cpiEq, hClkFr.progEq, hClkFr.privEq, fun x hx => ?_⟩
    · rw [hSp0, hStCtx]
      decide
    · rw [hSp0, hStCtx]
      decide
    · have kp (st : SvmState) (o v : Ptr) (ho : (contextPtr + o).toNat + 8 ≤ STACK_MEM_HI.toNat) :=
        keep (st := st) o v x hx ho
      refine Eq.trans ?_ (hClkFr.memEq x (hSp0 ▸ hx) id)
      simp (disch := decide) only [contextState, kp]
  have legsCtx j hj := (leg_kept hf (UInt64.lt_iff_toNat_lt.mp hj) (Nat.le_refl _) sf).trans
    (readCpi Leg.read b (legPtrAt (b.dataPtr 1) j))
  have legs j hj := (leg_kept hf (UInt64.lt_iff_toNat_lt.mp hj) (show contextPtr.toNat ≤ STACK_MEM_HI.toNat by decide)
    ff).trans (legsCtx j hj)
  have prep : MemStackOr b.sPre fresh (TxCommitFrame.dirtyData b []) := fun x hx =>
    ((sf.trans ff).above x (Nat.le_of_not_gt fun hs => hx (Or.inl hs))).trans (congrFun (b.sPreCpi_mem hCpi) x)
  refine ⟨fresh, prep, legs, Nat.le_trans (show 449 ≤ contextPtr.toNat - 320 by decide) ff.stack.1,
    Nat.le_trans ff.stack.2 (show contextPtr.toNat ≤ STACK_MEM_HI.toNat by decide), ff.cpi.trans sf.cpi,
    ff.caller.trans (sf.caller.trans hReset.2.2.2.2), ff.priv.trans sf.priv, hfresh.of_agree legsCtx fun x hx =>
      (sf.above x (Nat.le_trans (show STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat by decide) hx)).trans
        (congrFun (b.sPreCpi_mem hCpi) x), next⟩
private theorem empty_frame_read {α : Type} (codec : TypedStructCodec α)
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
  | state : u8 @ 108
/-- The SPL receipt together with its interpretation at the serialized account keys. -/
private structure TokenEffectGen (b : Slots c metas signers ix pid)
    (src dst mint auth : Fin 7) (amount : UInt64) (s t : SvmState) : Prop where
  spl : SplTransferPostGen s t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val) amount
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
private theorem xfer_pre (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty)) :
    AgaveAuto.TransferContext s (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) :=
  AgaveAuto.TransferContext.of_bundle ⟨6, src, mint, dst, auth, nd 6, nd src, nd mint, nd dst, nd auth, hne, htok⟩ pre
private theorem xfer_core (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    {s t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (priv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges) (hsrc : src ∉ dirty) (hdst : dst ∉ dirty)
    {amount : UInt64}
    (distinct : accKey s (b.slotPtr src.val) ≠ accKey s (b.slotPtr dst.val))
    (post : SplTransferPostGen s t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val)
      (b.slotPtr auth.val) amount) : TokenEffectGen b src dst mint auth amount s t := by
  obtain ⟨hSW, hDW, hSO, hDO, hSL, hDL, _, _, ms, md⟩ := post.pre
  have slotHdr i := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have sizeOf (i : Fin 7) (len : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165) :
      (b.acct i).data.size = 165 := by
    have size := AgaveAuto.readAccDataLen_of_dataFrame pre (nd i)
    exact size.symm.trans (congrArg UInt64.toNat len)
  have szS := sizeOf src hSL
  have szD := sizeOf dst hDL
  have reads (i : Fin 7) (clean : i ∉ dirty) (sz : (b.acct i).data.size = 165) :
      VaultTokenFields.read s (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data := by
    have fit : VaultTokenFields.size.toNat ≤ (b.acct i).data.size := sz ▸ by decide
    rw [VaultTokenFields.readBytes_eq_read_pre b (nd i) fit]
    have inside := FrameAuto.slot_data_span (nd i) (Nat.le_trans fit (Nat.le_add_right _ _))
    exact VaultTokenFields.read_eq_of_mem_agree (FrameAuto.slot_spanValid inside (nd i))
      (AgaveAuto.cleanSlot_unchanged pre inside (nd i) clean)
  have rS := reads src hsrc szS
  have rD := reads dst hdst szD
  have minted (i : Fin 7) (rd : VaultTokenFields.read s (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data)
      (mintEq : readPubkey s (b.dataPtr i.val) = accKey s (b.slotPtr mint.val)) : (b.acct i).splMint = b.key mint :=
    (congrArg VaultTokenFields.mint rd).symm.trans
      (by simpa [VaultTokenFields.read] using mintEq.trans (slotHdr mint).1)
  refine ⟨post, szS, szD, (callerFlags b nd src priv).2.mp hSW, (callerFlags b nd dst priv).2.mp hDW,
    (slotHdr src).2.1.symm.trans hSO, (slotHdr dst).2.1.symm.trans hDO, (slotHdr mint).1,
    minted src rS ms, minted dst rD md, rS, rD, distinct, ?_⟩
  exact (post.distinct distinct).1.imp (fun h => (congrArg VaultTokenFields.wallet rS).symm.trans
    (h.trans (slotHdr auth).1)) ((congrArg VaultTokenFields.delegateOpt rS).symm.trans ·)
private theorem TokenEffectGen.of_mem {b : Slots c metas signers ix pid} {s u t : SvmState}
    {src dst mint auth : Fin 7} {amt : UInt64} (receipt : TokenEffectGen b src dst mint auth amt s t)
    (same : s.mem = u.mem) (priv : s.callerSlotPrivileges = u.callerSlotPrivileges) :
    TokenEffectGen b src dst mint auth amt u t := by
  cases s
  cases u
  cases same
  cases priv
  exact { receipt with spl := { receipt.spl with effect := receipt.spl.effect } }
private theorem transfer_effect_user (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (htok : b.key 6 = splTokenProgId) (policy : CpiPolicyAgave pid hCpi) {amount : UInt64} {dec : UInt8}
    {t : SvmState} (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec (b.sPreCpi hCpi) = .ok () t) :
    TokenEffectGen b 3 5 4 2 amount b.sPre t := by
  have pre : MemStackOr b.sPre (b.sPreCpi hCpi) (TxCommitFrame.dirtyData b []) := fun _ _ => rfl
  have ctx := xfer_pre b nd (src := 3) (dst := 5) (mint := 4) (auth := 2) (by decide) htok pre
  have pol : CpiPolicyAgave (bytesToPubkey (b.sPreCpi hCpi).callerProgramId) (b.sPreCpi hCpi).cpiHandler := by
    change CpiPolicyAgave (bytesToPubkey (pubkeyToBytes pid)) hCpi
    rwa [bytesToPubkey_pubkeyToBytes]
  have post := spl_transfer_checked_postgen_spec pol
    ⟨show 376 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
    (TransferGeometry.of_context ctx).1 (fun _ => ctx.disjoint) run
  exact (xfer_core b nd pre rfl (by decide) (by decide) ctx.distinct post.1).of_mem (b.sPreCpi_mem hCpi) rfl
private theorem transfer_effect_signed (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7} (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (hsrc : src ∉ dirty) (hdst : dst ∉ dirty) (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s)
    {amount : UInt64} {dec : UInt8} {bump : UInt8}
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val)
      (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val)
      amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () t) :
    TokenEffectGen b src dst mint auth amount s t ∧ (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (AccountView.keyPtr (b.slotPtr 0))) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  obtain ⟨_, hCpiS, hCaller, hPriv, room⟩ := signer
  have ctx := xfer_pre b nd (mint := mint) (auth := auth) hne htok pre
  have pol : CpiPolicyAgave (bytesToPubkey s.callerProgramId) s.cpiHandler := by
    rwa [hCpiS, hCaller, bytesToPubkey_pubkeyToBytes]
  have info := b.slot_info (nd 0)
  have key := keyPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 7).val) (by omega)
  obtain ⟨post, _, priv, _⟩ := spl_transfer_checked_signed_postgen_spec pol room
    (TransferGeometry.of_context ctx).1 (key ▸ Nat.le_trans info.1 (Nat.le_add_right _ 8)) (b.keyPtr_spanValid (nd 0)).2
    (fun _ => ctx.disjoint) run
  refine ⟨xfer_core b nd pre hPriv hsrc hdst ctx.distinct post, fun hn => ?_⟩
  have hKey (j : Fin 7) : accKey s (b.slotPtr j.val) = b.key j :=
    (b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd j))).1
  have hNoSig : ∀ a ∈ [b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val],
      accKey s a = accKey s (b.slotPtr auth.val) → accCallerSigner s a = false := by
    intro a ha hk
    have go (j : Fin 7) (heq : accKey s (b.slotPtr j.val) = accKey s (b.slotPtr auth.val)) :
        accCallerSigner s (b.slotPtr j.val) = false := by
      have hkj : b.key j = b.key auth := (hKey j).symm.trans (heq.trans (hKey auth))
      exact (Bool.not_eq_true _).mp (mt (callerFlags b nd j hPriv).1.mp (hkj ▸ hn))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact go src hk
    · exact go mint hk
    · exact go dst hk
    · exact go auth hk
  have pda := (priv.2.2 hNoSig).1
  rwa [hCaller, hKey auth] at pda
private abbrev FrameGen (b : Slots c metas signers ix pid) (src dst : Fin 7) (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    t.mem x = s.mem x
private theorem tokenWritesWithin (b : Slots c metas signers ix pid) {j : Fin 7} (nd : b.nonDup j = true)
    (k : UInt64) (fit : 64 + k.toNat ≤ 10240) : FrameAuto.WithinSlot b j (b.dataPtr j.val + 64) k ∧
      FrameAuto.WithinSlot b j (b.slotPtr j.val + ABI.accLamportsOffset) 8 :=
  ⟨FrameAuto.slot_data_subspan nd (by change 64 + k.toNat ≤ (b.acct j).data.size + 10240
                                      omega),
   FrameAuto.slot_subspan nd (by change 80 ≤ 88 + _ + _
                                 omega)⟩
private theorem mintMagic (a : ChainAcct) : a.splMint.w0.toUInt32 = byteArrayReadU32 a.data 0 := by
  change ((byteArrayReadU32 a.data 0).toUInt64 ||| ((byteArrayReadU32 a.data 4).toUInt64 <<< 32)).toUInt32 = _
  rw [UInt64.toUInt32_or, UInt32.toUInt32_toUInt64,
    show ((byteArrayReadU32 a.data 4).toUInt64 <<< 32).toUInt32 = 0 from
      UInt32.toBitVec_inj.mp (by simp [UInt64.toBitVec_toUInt32]),
    UInt32.or_zero]
private theorem tok_commit (b : Slots c metas signers ix pid) {i : Fin 7} (nd : b.nonDup i = true)
    {post t : SvmState} (hz : (b.acct i).data.size = 165) (hw : metaIsWritable metas (b.key i) = true)
    (length : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (owner : accOwner t (b.slotPtr i.val) = (b.acct i).owner) (mint : splMint t (b.slotPtr i.val) = (b.acct i).splMint)
    (hSame : ∀ x, inSpanNat (b.slotPtr i.val) 253 x → post.mem x = t.mem x) :
    ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧ a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧
      a'.splMint = splMint t (b.slotPtr i.val) ∧ a'.splOwner = splOwner t (b.slotPtr i.val) ∧
      a'.splAmount = splBalance t (b.slotPtr i.val) ∧ a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧
      a'.splState = splState t (b.slotPtr i.val) ∧ byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0 := by
  have header : AccMemUnchanged post t (b.slotPtr i.val) 253 := hSame
  have valid := FrameAuto.slot_spanValid (slotPrefix (b := b) (i := i) (w := 253)) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans length
  have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ ((header.readPubkey (off := ABI.accOwnerOffset) valid
    (by decide)).trans owner) ((congrArg UInt64.toNat len).trans hz.symm)
  have fit : VaultTokenFields.size.toNat ≤ (b.acct i).data.size := hz ▸ by decide
  have fields := (rd.readStruct (svm_codec VaultTokenFields) fit).trans (VaultTokenFields.read_eq_of_mem_agree
    (FrameAuto.slot_spanValid (FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)) nd)
    (header.subspan (off := ABI.accDataOffset) valid (by decide)).symm)
  have postMint : _ = splMint t (b.slotPtr i.val) := congrArg VaultTokenFields.mint fields
  exact ⟨_, rd.lookup, rd.owner_eq, rd.data_size_eq.trans hz, postMint, congrArg VaultTokenFields.wallet fields,
    congrArg VaultTokenFields.amount fields, congrArg VaultTokenFields.delegateOpt fields,
    congrArg VaultTokenFields.state fields,
    (mintMagic _).symm.trans ((congrArg (fun k : Pubkey => k.w0.toUInt32) (postMint.trans mint)).trans (mintMagic _))⟩
private theorem transfer_in_slots (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (src dst : Fin 7) {x : Ptr} (hx : SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) :
    b.inDirtySlots [src.val, dst.val] x := by
  have inside (i : Fin 7) (hi : i.val ∈ [src.val, dst.val]) {p w} (fit : FrameAuto.WithinSlot b i p w)
      (atByte : inSpan p w x) : b.inDirtySlots [src.val, dst.val] x :=
    ⟨i, hi, nd i, Nat.le_trans fit.1 atByte.1, Nat.lt_of_lt_of_le atByte.2 fit.2⟩
  obtain ⟨sd, sl⟩ := tokenWritesWithin b (nd src) 65 (by decide)
  obtain ⟨dd, dl⟩ := tokenWritesWithin b (nd dst) 8 (by decide)
  exact hx.elim (inside src (by simp) sd) fun h => h.elim (inside dst (by simp) dd) fun h =>
    h.elim (inside src (by simp) sl) (inside dst (by simp) dl)
private theorem eff_frame_slots {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} {s t : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b src dst mint auth amount s t) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x :=
  fun x hx hn => eff.spl.frame x hx (mt (transfer_in_slots b nd src dst) hn)
private theorem frameGen_to_slots (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} {s t : SvmState} (frame : FrameGen b src dst s t) : FrameSlots b src dst s t :=
  fun x hlo hx => frame x hlo (fun hor => hx (hor.elim Or.inl (fun h => Or.inr (transfer_in_slots b nd src dst h))))
private theorem finalizeGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint auth : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post s t : SvmState}
    (htok : b.key 6 = splTokenProgId)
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
  have different {i j : Fin 7} (hi : i.val ∈ [0, 1]) (hj : j.val ∉ [0, 1]) : i ≠ j := fun h => hj (h ▸ hi)
  have frSlots := frameGen_to_slots b nd frame
  have rbD := core_readback_slots b nd frSlots (different (i := 0) (by decide) hsrcN)
    (different (i := 0) (by decide) hdstN) d.writable
  have rbA := core_readback_slots b nd frSlots (different (i := 1) (by decide) hsrcN)
    (different (i := 1) (by decide) hdstN) a.writable
  let d' := (commitTx c metas signers post).acctOrEmpty (b.key 0)
  let a' := (commitTx c metas signers post).acctOrEmpty (b.key 1)
  have hdr : Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) := rbD.readStruct (svm_codec Dex) d.fits
  have srcMint := eff.spl.srcMint.trans eff.mintKey
  have dstMint := eff.spl.dstMint.trans eff.mintKey
  obtain ⟨s', hsc, hso, hssz, hsm, hsw, hsa, hsd, hss, hsmg⟩ :=
    tok_commit b (nd src) eff.srcSize eff.srcWritable eff.spl.srcLen (eff.spl.srcOwner.trans eff.srcOwner.symm)
      (srcMint.trans eff.srcMintPre.symm) sameSrc
  obtain ⟨d2, hdc2, hdo2, hdsz2, hdm', hdw', hda', hdd', hds', hdmg⟩ :=
    tok_commit b (nd dst) eff.dstSize eff.dstWritable eff.spl.dstLen (eff.spl.dstOwner.trans eff.dstOwner.symm)
      (dstMint.trans eff.dstMintPre.symm) sameDst
  obtain ⟨_, funded, noOverflow, debit, credit⟩ := eff.spl.effect.2.resolve_left (eff.distinct ∘ And.left)
  have srcBal : splBalance s (b.slotPtr src.val) = (b.acct src).splAmount :=
    congrArg VaultTokenFields.amount eff.srcRead
  have dstBal : splBalance s (b.slotPtr dst.val) = (b.acct dst).splAmount :=
    congrArg VaultTokenFields.amount eff.dstRead
  rw [srcBal] at funded debit
  rw [dstBal] at noOverflow credit
  have dexRead := hdr.trans (hd.trans (congrArg du dp.symm))
  have stRead := (rbA.readStruct codec a.fits).trans (ha.trans (congrArg au (a.readPre codec (nd 1)).symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) : Conserves (Dex.readBytes d'.data) :=
    hdr ▸ hc (dp ▸ hOld)
  have other k (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :=
    other_slots b frSlots h0 h1 hs ht
  have untouched := fun k a h0 h1 hs ht => (other k h0 h1 hs ht).1 a
  refine ⟨?_, fun _ => ⟨hd, ha, hc, ⟨d', rbD.lookup, dexRead⟩, fun h => ⟨d', rbD.lookup, conRead h⟩,
    ⟨a', rbA.lookup, stRead⟩, ⟨s', hsc, funded, hsa.trans debit⟩, ⟨d2, hdc2, noOverflow, hda'.trans credit⟩,
    untouched⟩⟩
  refine ⟨Or.inl htok, frSlots, ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩,
    fun h => ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨a', rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    fun _ => ⟨frame, eff.srcSize, eff.dstSize, eff.srcOwner, eff.dstOwner, eff.srcMintPre, eff.dstMintPre,
      ⟨s', hsc, hso, hssz, hsm.trans srcMint,
        hsw.trans (eff.spl.srcOwnerKept.trans (congrArg VaultTokenFields.wallet eff.srcRead)),
        hss.trans eff.spl.srcState,
        fun h0 => hsd.trans (eff.spl.srcNoDelegate ((congrArg VaultTokenFields.delegateOpt eff.srcRead).trans h0)),
        funded, hsa.trans debit, hsmg⟩,
      ⟨d2, hdc2, hdo2, hdsz2, hdm'.trans dstMint,
        hdw'.trans (eff.spl.dstOwnerKept.trans (congrArg VaultTokenFields.wallet eff.dstRead)),
        hds'.trans eff.spl.dstState,
        hdd'.trans (eff.spl.dstDelegate.trans (congrArg VaultTokenFields.delegateOpt eff.dstRead)),
        noOverflow, hda'.trans credit, hdmg⟩⟩,
    fun h22 => absurd (htok.symm.trans h22) (by decide),
    fun h22 => absurd (htok.symm.trans h22) (by decide),
    fun k old h0 h1 hs hd hk => ⟨old, untouched k old h0 h1 hs hd hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other k h0 h1 hs ht).2⟩
private theorem deposit_frame (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {t post : SvmState} {amount : UInt64} (eff : TokenEffectGen b 3 5 4 2 amount b.sPre t)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameGen b 3 5 b.sPre post ∧
      (∀ x, inSpanNat (b.slotPtr 3) 253 x → post.mem x = t.mem x) ∧
      (∀ x, inSpanNat (b.slotPtr 5) 253 x → post.mem x = t.mem x) := by
  have writes : MemStackOr t post (TxCommitFrame.dirtyData b [0, 1]) :=
    tail.weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, List.map_subset (f := Fin.val) sub hi, hn, hx⟩
  have clean (i : Fin 7) (hc : i ∉ ([0, 1] : List (Fin 7))) (x : Ptr) (hx : inSpanNat (b.slotPtr i.val) 253 x) :
      post.mem x = t.mem x := (AgaveAuto.cleanSlot_unchanged writes (slotPrefix (w := 253)) (nd i) hc x hx).symm
  refine ⟨fun x hx h => ?_, clean 3 (by decide), clean 5 (by decide)⟩
  exact (writes x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx),
    (not_or.mp h).1⟩)).trans (eff.spl.frame x hx (not_or.mp h).2)
private theorem withdraw_frame (b : Slots c metas signers ix pid) {src dst mint auth : Fin 7} {s post : SvmState}
    {amount : UInt64} (eff : TokenEffectGen b src dst mint auth amount s post)
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameGen b src dst b.sPre post := fun x hx h =>
  (eff.spl.frame x hx (not_or.mp h).2).trans ((pre.weaken fun _ ⟨i, hi, hn, hp⟩ =>
    ⟨i, List.map_subset (f := Fin.val) sub hi, hn, hp⟩) x
    (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx),
      (not_or.mp h).1⟩))
private theorem xfer_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {s t : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b src dst mint auth amount s t) (d : StateSlot b i codec.size)
    (hs : i ≠ src) (ht : i ≠ dst) : codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  xfer_slots_keeps_state codec nd (eff_frame_slots nd eff) d hs ht
private theorem checkedAmount (b : Slots c metas signers ix pid) (len : 9 ≤ UInt64.ofNat ix.size)
    {tail : UInt64 → SolanaM Unit} {t : SvmState}
    (run : (do
      let amount ← loadU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) 1
      SolanaM.require (amount > 0) PErr.invalidParams
      tail amount) (b.sPreCpi hCpi) = .ok () t) :
    0 < byteArrayReadU64 ix 1 ∧ tail (byteArrayReadU64 ix 1) (b.sPreCpi hCpi) = .ok () t := by
  svm_peel_body run
  rw [amount_read b len] at hreq run
  exact ⟨hreq, run⟩
private theorem pre_gen {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {sz : UInt64} {magic : UInt32} (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hDex : (b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
      byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX)
    (hState : (b.acct 1).data.size = sz.toNat ∧ (b.acct 1).owner = pid ∧
      byteArrayReadU32 (b.acct 1).data 0 = magic) : PreGen codec b sz magic :=
  ⟨hDex.2.1, hDex.1, hDex.2.2, Dex.readBytes_eq_read_pre b (nd 0) d.fits,
    hState.2.1, hState.1, hState.2.2, a.readPre codec (nd 1), d.present, a.present⟩
private abbrev MarketDepositFacts (b : Slots c metas signers ix pid) (post : UInt64 → Prop) : Prop :=
  let amount := byteArrayReadU64 ix 1
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
    (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧ post amount
private abbrev MarketDepositGeneral (b : Slots c metas signers ix pid) (post : Prop) : Prop :=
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
private structure MarketTransferSpecs (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop where
  creditInsurance : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
        MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
          (fun m => {m with insurance := m.insurance + amount}) hCpi post ∧
          (Market.readBytes (b.acct 1).data).insurance.toNat + amount.toNat < 2 ^ 64)
  creditBuffer : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
        MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
          (fun m => {m with buffer := m.buffer + amount}) hCpi post ∧
          (Market.readBytes (b.acct 1).data).buffer.toNat + amount.toNat < 2 ^ 64)
  insurance : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDebitFacts b vaultSlots Market.insuranceAuth Market.insurance
          (fun _ => byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
          (fun m => {m with insurance := m.insurance - amount}) hCpi post)
  buffer : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid,
        MarketDebitFacts b vaultSlots Market.bufferAuth Market.buffer (fun _ => byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
          (fun m => {m with buffer := m.buffer - amount}) hCpi post)
  reward : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
          (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 4 amount (VaultResult (svm_codec Market) b 4 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
          (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) hCpi post)
/-- Signed market withdrawal result unified across SPL Token and Token-2022. -/
private theorem marketWithdraw_res {sl : TransferSlots}
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 Market.size)
    (auth : Authorization b sl) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {s1 s2 post : SvmState} {amount : UInt64} {du : Dex → Dex} {mu : Market → Market}
    (hs1 : sl.vault ≠ sl.counterparty) (hs2 : sl.mint ≠ sl.vault) (hs3 : sl.mint ≠ sl.counterparty)
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s2)
    (fwCpi : MemStackOr (b.sPreCpi hCpi) s2 (TxCommitFrame.dirtyData b [1, 0]))
    (fw : MemStackOr b.sPre s2 (TxCommitFrame.dirtyData b [1, 0]))
    (midD : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0))
    (midM : Market.read s2 (b.dataPtr 1) = Market.read s1 (b.dataPtr 1))
    (hd2 : Dex.read s2 (b.dataPtr 0) = du (Dex.read s1 (b.dataPtr 0)))
    (hm1 : Market.read s1 (b.dataPtr 1) = mu (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr sl.vault.val)
      (b.slotPtr sl.mint.val) (b.slotPtr sl.counterparty.val) (b.slotPtr sl.vault.val)
      amount (Dex.read s2 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s2 (b.dataPtr 0)).vaultBump s2 = .ok () post) :
    (b.key sl.vault ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key sl.vault)) ∧
    VaultResult (svm_codec Market) b sl.vault sl.counterparty sl.mint amount du mu hCpi post := by
  rcases auth.tokenProgram with hTok | hTok22
  · have not10 {k : Fin 7} (hk : k.val ∉ [0, 1]) : k ∉ ([1, 0] : List (Fin 7)) := fun h => hk (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      exact h.elim (fun e => Or.inr (congrArg Fin.val e)) (fun e => Or.inl (congrArg Fin.val e)))
    obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := sl.vault) (dst := sl.counterparty)
      (mint := sl.mint) (auth := sl.vault) hs1 hTok fw (not10 hvN) (not10 hcN) signer hXfer
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (fun eq => hvN (by simp [← eq]))
      (fun eq => hcN (by simp [← eq]))
    have postM := xfer_keeps_state (svm_codec Market) nd eff a (fun eq => hvN (by simp [← eq]))
      (fun eq => hcN (by simp [← eq]))
    dsimp only [Fin.val_zero, Fin.val_one] at postD postM
    have frameAll := withdraw_frame b eff fw (by decide)
    refine ⟨pda_from_dex_key (nd 0) fw hpda,
      finalizeGen (svm_codec Market) b nd d a hTok eff hvN hcN frameAll (fun _ _ => rfl) (fun _ _ => rfl)
        (by rw [postD, hd2, midD]) ?_ hCon⟩
    change Market.read post (b.dataPtr 1) = _
    rw [postM, midM, hm1, readCpi Market.read b (b.dataPtr 1)]
  · exact marketWithdraw_tok22_res b nd d a hTok22 hPol hNe22 hs1 hs2 hs3 hvN hcN
      signer fwCpi fw midD midM hd2 hm1 hCon hXfer
/-- Lift non-wrapping `UInt64` vault and bucket additions into `Dex` bucket conservation. -/
private theorem deposit_conserves_u64 {v' v c' c a : UInt64} (ovV : v.toNat + a.toNat < 2 ^ 64)
    (ovC : c.toNat + a.toNat < 2 ^ 64) (hv : v' = v + a) (hc : c' = c + a) :
    v'.toNat = v.toNat + a.toNat ∧ c'.toNat = c.toNat + a.toNat := by
  subst hv hc
  exact ⟨MathAuto.toNat_add_eq ovV, MathAuto.toNat_add_eq ovC⟩
/-- Lift non-wrapping `UInt64` vault and bucket subtractions into `Dex` bucket conservation. -/
private theorem withdraw_conserves_u64 {v' v c' c a : UInt64} (leV : a.toNat ≤ v.toNat) (leC : a.toNat ≤ c.toNat)
    (hv : v' = v - a) (hc : c' = c - a) :
    v'.toNat = v.toNat - a.toNat ∧ c'.toNat = c.toNat - a.toNat := by
  subst hv hc
  exact ⟨u64_sub_toNat_noWrap leV, u64_sub_toNat_noWrap leC⟩
/-- Token transfers leave all 8 portfolio leg slots unchanged. -/
private theorem legs_of_transfer {b : Slots c metas signers ix pid} {s t : SvmState} {src dst mint auth : Fin 7}
    (nd : ∀ i, b.nonDup i = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (eff : TokenEffectGen b src dst mint auth amount s t)
    (hs : (1 : Fin 7) ≠ src := by decide) (hd : (1 : Fin 7) ≠ dst := by decide) : SameLegs b s t :=
  legs_of_slots_transfer nd fit (eff_frame_slots nd eff) hs hd
private theorem legs_of_hdr_write {b : Slots c metas signers ix pid}
    {aFull : StateSlot b 1 portfolioLayout.totalSize} {s t : SvmState} {off : UInt64}
    (hOff : off.toNat + 8 ≤ PortfolioHeader.size.toNat)
    (hw : StructMemWrites (b.dataPtr 1) [⟨off, 8⟩] s t) : SameLegs b s t := fun _ hj =>
  legLens.readElem_eq_of_hdr_structWrites aFull.span hj (fun _ hg => (List.mem_singleton.mp hg) ▸ hOff) hw
/-- Peel capital load, margin arithmetic/check, and debited capital store in `handleWithdrawCollateral`. -/
private theorem withdrawCollateral_margin_check (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (a : StateSlot b 1 PortfolioHeader.size) {fresh post : SvmState}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges fresh)
    (preP : PortfolioHeader.read fresh (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1))
    {rest : SolanaM Unit}
    (h : (do
      let freeCap ← PortfolioHeader.get_capital (AccountView.dataPtr (b.slotPtr 1))
      let remFree ← checkedSub64 freeCap (byteArrayReadU64 ix 1) PErr.insufficientFunds
      let totCap ← checkedAdd64 remFree (← PortfolioHeader.get_totalLockedMm (AccountView.dataPtr (b.slotPtr 1)))
      SolanaM.require (totCap >= (← PortfolioHeader.get_totalIm (AccountView.dataPtr (b.slotPtr 1))))
        PErr.insufficientMargin
      PortfolioHeader.set_capital (AccountView.dataPtr (b.slotPtr 1)) remFree
      rest) fresh = .ok () post) :
    ∃ sp : SvmState,
      byteArrayReadU64 ix 1 ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - (byteArrayReadU64 ix 1).toNat +
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat ∧
      PortfolioHeader.read sp (b.dataPtr 1) =
        { PortfolioHeader.read fresh (b.dataPtr 1) with
          capital := (PortfolioHeader.read fresh (b.dataPtr 1)).capital - byteArrayReadU64 ix 1 } ∧
      VaultSigner hCpi pid b.sPre.callerSlotPrivileges sp ∧
      MemStackOr fresh sp (TxCommitFrame.dirtyData b [1]) ∧
      StructMemWrites (b.dataPtr 1) [{ off := PortfolioHeader.capitalOff, size := 8 }] fresh sp ∧
      rest sp = .ok () post := by
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff (b.dataPtr 1)) h
  obtain ⟨hsub, subNat, h⟩ := HandlerStepAuto.step_sub h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalLockedMm_ok_iff (b.dataPtr 1)) h
  obtain ⟨_, addNat, h⟩ := HandlerStepAuto.step_add h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalIm_ok_iff (b.dataPtr 1)) h
  obtain ⟨hreq, h⟩ := SvmPeel.bind_require_ok h
  have hcap := UInt64.le_iff_toNat_le.mpr hsub
  rw [preP] at hcap
  have hmargin := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hreq)
  rw [addNat, subNat, preP] at hmargin
  obtain ⟨_, sp, hset, h⟩ := (bind_ok_iff ..).mp h
  have hpRun := PortfolioHeader.read_after_set_capital _ _ _ sp a.span hset
  refine ⟨sp, hcap, hmargin, hpRun.1, (storeU64_ok_iff ..).mp hset ▸ signer,
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hpRun.2, hpRun.2, h⟩
/-- Lift `Dex.sub_totalCapital` and `Dex.sub_vaultBalance` in `handleWithdrawCollateral`. -/
private theorem withdrawCollateral_dex_fields (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) {sp post : SvmState}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges sp) {rest : SolanaM Unit}
    (h : (do
      let _ ← Dex.sub_totalCapital (AccountView.dataPtr (b.slotPtr 0)) (byteArrayReadU64 ix 1)
      let _ ← Dex.sub_vaultBalance (AccountView.dataPtr (b.slotPtr 0)) (byteArrayReadU64 ix 1)
      rest) sp = .ok () post) :
    ∃ (sc s4 : SvmState),
      Dex.read sc (b.dataPtr 0) =
        { Dex.read sp (b.dataPtr 0) with
          totalCapital := (Dex.read sp (b.dataPtr 0)).totalCapital - byteArrayReadU64 ix 1 } ∧
      (byteArrayReadU64 ix 1).toNat ≤ (Dex.read sp (b.dataPtr 0)).totalCapital.toNat ∧
      Dex.read s4 (b.dataPtr 0) =
        { Dex.read sc (b.dataPtr 0) with
          vaultBalance := (Dex.read sc (b.dataPtr 0)).vaultBalance - byteArrayReadU64 ix 1 } ∧
      (byteArrayReadU64 ix 1).toNat ≤ (Dex.read sc (b.dataPtr 0)).vaultBalance.toNat ∧
      VaultSigner hCpi pid b.sPre.callerSlotPrivileges s4 ∧
      MemStackOr sp s4 (TxCommitFrame.dirtyData b [0]) ∧ rest s4 = .ok () post := by
  obtain ⟨_, sc, ca, leD, fd, _, write1, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_totalCapital (b.dataPtr 0) _ _ v _ t d.span)
  obtain ⟨_, s4, va, leV, fv, _, write2, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  exact ⟨sc, s4, ca, leD, va, leV, (signer.sub write1).sub write2, fd.trans_same fv, h⟩
private theorem deposit_unified {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {t post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (auth : Authorization b vaultSlots) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).decimals
      (b.sPreCpi hCpi) = .ok () t)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1])
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read t (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read t (b.dataPtr 1)))
    (hCon : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) →
      Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post ∧
    ((b.acct 1).data.size = portfolioLayout.totalSize.toNat → ∀ j : Nat, j < 8 →
      Leg.read t (b.dataPtr 1 + 144 + UInt64.ofNat j * 104) =
        Leg.read b.sPre (b.dataPtr 1 + 144 + UInt64.ofNat j * 104)) := by
  rcases auth.tokenProgram with hTok | hTok22
  · have eff := transfer_effect_user b nd hTok hPol hXfer
    obtain ⟨frameAll, sameS, sameD⟩ := deposit_frame b nd eff tail sub
    have preD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have preA := xfer_keeps_state codec nd eff a (by decide) (by decide)
    dsimp only [Fin.val_zero, Fin.val_one] at preD preA
    exact ⟨frameGen_to_slots b nd frameAll, fun _ => eff.auth, preD, preA,
      finalizeGen codec b nd d a hTok eff (by decide) (by decide) frameAll sameS sameD
        (hd.trans (congrArg du preD)) (ha.trans (congrArg au preA)) (hCon preD),
      fun hsz j hj => legs_of_transfer nd (Nat.le_of_eq hsz.symm) eff (by decide) (by decide) j hj⟩
  · obtain ⟨frSlots, hFr, preD, preA, hRes⟩ := deposit_tok22_common codec b nd d a (du := du) (au := au)
      hTok22 hPol hNe22 hXfer tail sub hd ha hCon
    exact ⟨frSlots, fun hSpl => absurd (hSpl.symm.trans hTok22) (by decide), preD, preA, hRes,
      fun hsz j hj => (legs_of_slots_transfer (src := 3) (dst := 5) nd (Nat.le_of_eq hsz.symm)
        hFr (by decide) (by decide) j hj).trans (readCpi Leg.read b (b.dataPtr 1 + 144 + UInt64.ofNat j * 104))⟩
private theorem marketTransfers (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState} :
    MarketTransferSpecs c metas signers ix pid hCpi post := by
  refine ⟨?creditInsurance, ?creditBuffer, ?insurance, ?buffer, ?reward⟩
  all_goals intro run
  case' creditInsurance => unfold handleDepositInsurance at run
  case' creditBuffer => unfold handleDepositBuffer at run
  case' insurance => unfold handleWithdrawInsurance at run
  case' buffer => unfold handleWithdrawBuffer at run
  case' reward => unfold handleClaimReward at run
  all_goals
    simp only [VaultTransferAccs.unpack, RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
    obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
    obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨sig, wd, wa, run⟩ := vaultFlags b nd run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
    obtain ⟨d, fd, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
    obtain ⟨a, fa, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
    obtain ⟨hlink, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  case' creditInsurance | creditBuffer =>
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    svm_step_one run
    obtain ⟨hstatus, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    svm_step_one run
    obtain ⟨⟨⟩, t, hXfer, run⟩ := (bind_ok_iff ..).mp run
  case' creditInsurance =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance + byteArrayReadU64 ix 1,
              totalInsurance := d.totalInsurance + byteArrayReadU64 ix 1}
    let mNew : Market → Market := fun m => {m with insurance := m.insurance + byteArrayReadU64 ix 1}
    obtain ⟨_, _, ma, ovM, fm, _, _, run⟩ := fieldStep (nd 1) a run
      (fun v t => Market.read_after_add_insurance (b.dataPtr 1) _ v _ t a.span)
    obtain ⟨_, _, da, ovD, fd', _, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_totalInsurance (b.dataPtr 0) _ v _ t d.span)
  case' creditBuffer =>
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance + byteArrayReadU64 ix 1,
              totalBuffer := d.totalBuffer + byteArrayReadU64 ix 1}
    let mNew : Market → Market := fun m => {m with buffer := m.buffer + byteArrayReadU64 ix 1}
    obtain ⟨_, _, ma, ovM, fm, _, _, run⟩ := fieldStep (nd 1) a run
      (fun v t => Market.read_after_add_buffer (b.dataPtr 1) _ v _ t a.span)
    obtain ⟨_, _, da, ovD, fd', _, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_totalBuffer (b.dataPtr 0) _ v _ t d.span)
  case' creditInsurance | creditBuffer =>
    obtain ⟨_, _, va, ovV, fv, _, _, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
    have fdv := fd'.trans_same fv
    have midD := d.keep (svm_codec Dex) (nd 0) fm
    have postM := a.keep (svm_codec Market) (nd 1) fdv
    dsimp only [Fin.val_zero, Fin.val_one] at midD postM
    have hlink' := linkKey Market.read Market.dex (j := 1) (nd 0) hlink
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have hStRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
    obtain ⟨_, hAuth, _, preM, hRes, _⟩ := deposit_unified (svm_codec Market) b nd d a (du := dNew) (au := mNew)
      auth hPol hNe22 hXfer (writes_join fm fdv) (by simp [or_comm]) (by rw [va, da, midD]) (by
        change Market.read post (b.dataPtr 1) = _
        rw [postM, ma]) (fun hPreD hCon => by
        rw [da, midD, hPreD] at ovV
        rw [midD, hPreD] at ovD
        unfold Conserves at hCon ⊢
        dsimp only [dNew] at hCon ⊢
        simp only [MathAuto.toNat_add_eq ovD, MathAuto.toNat_add_eq ovV]
        omega)
    change Market.read t (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) at preM
    refine ⟨b, auth, hpos, hlink', ((Bool.or_eq_true _ _).mp hstatus).imp beq_iff_eq.mp beq_iff_eq.mp, hAuth, hPre, ?_⟩
    exact ⟨hRes.1, by rwa [hStRead, ← preM]⟩
  case' insurance | buffer =>
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [b.sPreCpi_readPubkey] at hnon
    obtain ⟨auth, run⟩ := checkedTransfer nd vaultSlots sig (by decide) run
    obtain ⟨hpos, run⟩ := checkedAmount b (of_decide_eq_true len) run
    svm_step_one run
    obtain ⟨hfund, run⟩ := SvmPeel.bind_require_ok run
    rw [readCpi Market.read b] at hfund
    let sl := vaultSlots
  case' reward =>
    obtain ⟨auth, run⟩ := checkedTransfer nd rewardSlots sig (by decide) run
    obtain ⟨hnon, hauth, run⟩ := checkedAuthority run
    rw [b.sPreCpi_readPubkey] at hnon
    replace run := SvmPeel.bind_loadU64_ok run
    rw [amount_read b (of_decide_eq_true len)] at run
    svm_step_one run
    obtain ⟨hb, run⟩ := SvmPeel.bind_require_ok run
    obtain ⟨hpos, hfund⟩ := (Bool.and_eq_true_iff).mp hb
    replace hpos := of_decide_eq_true hpos
    have hP1 : AccountView.dataPtr (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
        b.slotPtr 6, (⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ : LeanSVM.ByteSlice),
        b.progIdPtr).2.fst = b.dataPtr 1 := rfl
    rw [hP1, readCpi Market.read b] at hpos hfund run
    let sl := rewardSlots
  case' insurance | buffer | reward =>
    have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges (b.sPreCpi hCpi) :=
      ⟨hPol, rfl, rfl, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  case' insurance =>
    let authority := Market.insuranceAuth
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - byteArrayReadU64 ix 1,
              totalInsurance := d.totalInsurance - byteArrayReadU64 ix 1}
    let mNew : Market → Market := fun m => {m with insurance := m.insurance - byteArrayReadU64 ix 1}
    have marketWrite := Market.read_after_sub_insurance (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalInsurance (b.dataPtr 0)
  case' buffer =>
    let authority := Market.bufferAuth
    let dNew : Dex → Dex := fun d =>
      {d with vaultBalance := d.vaultBalance - byteArrayReadU64 ix 1,
              totalBuffer := d.totalBuffer - byteArrayReadU64 ix 1}
    let mNew : Market → Market := fun m => {m with buffer := m.buffer - byteArrayReadU64 ix 1}
    have marketWrite := Market.read_after_sub_buffer (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalBuffer (b.dataPtr 0)
  case' reward =>
    let authority := Market.rewardRecipient
    let dNew : Dex → Dex := fun d =>
      {d with
        vaultBalance := d.vaultBalance -
          if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
          else byteArrayReadU64 ix 1,
        totalRewards := d.totalRewards -
          if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
          else byteArrayReadU64 ix 1}
    let mNew : Market → Market := fun m =>
      {m with rewardAccrued := m.rewardAccrued -
        if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
        else byteArrayReadU64 ix 1}
    have marketWrite := Market.read_after_sub_rewardAccrued (b.dataPtr 1)
    have dexWrite := Dex.read_after_sub_totalRewards (b.dataPtr 0)
  all_goals
    obtain ⟨_, _, ma, _, fm, _, write, run⟩ := fieldStep (nd 1) a run (fun v t => marketWrite _ _ v _ t a.span)
    have signer := signer.sub write
    obtain ⟨_, _, da, leD, fd', _, write, run⟩ := fieldStep (nd 0) d run (fun v t => dexWrite _ _ v _ t d.span)
    have signer := signer.sub write
    obtain ⟨_, _, va, leV, fv, _, write, run⟩ := fieldStep (nd 0) d run
      (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
    have signer := signer.sub write
    svm_peel_body run
    have fdv := fd'.trans_same fv
    have fwCpi : MemStackOr (b.sPreCpi hCpi) _ (TxCommitFrame.dirtyData b [1, 0]) := writes_join fm fdv
    have fw : MemStackOr b.sPre _ (TxCommitFrame.dirtyData b [1, 0]) :=
      fun x hnot => (fwCpi x hnot).trans (congrFun (b.sPreCpi_mem hCpi) x)
    have midD : Dex.read _ (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
      (d.keep (svm_codec Dex) (nd 0) fm).trans (readCpi Dex.read b _)
    have midM := a.keep (svm_codec Market) (nd 1) fdv
    dsimp only [Fin.val_zero, Fin.val_one] at midM
    have hPre := pre_gen (svm_codec Market) nd d a fd fa
    have hleV' := leV
    rw [da, midD, ← hPre.dexRead] at hleV'
    obtain ⟨hpda, hRes⟩ := marketWithdraw_res b nd d a auth hPol hNe22 (du := dNew) (mu := mNew)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      signer fwCpi fw midD midM (by rw [va, da]) ma (fun hCon => by
        rw [da, midD] at leV
        rw [midD] at leD
        dsimp only [Conserves, dNew] at leV hCon ⊢
        obtain ⟨hV, hB⟩ := withdraw_conserves_u64 leV leD rfl rfl
        rw [hV, hB]
        omega) run
    first
      | exact ⟨b, auth, linkKey Market.read Market.dex (j := 1) (nd 0) hlink, hnon,
          linkKey Market.read authority (j := 1) (nd 2) hauth, hpos, of_decide_eq_true hfund, hpda, hleV', hPre, hRes.1⟩
      | exact ⟨b, auth, linkKey Market.read Market.dex (j := 1) (nd 0) hlink, hnon,
          linkKey Market.read authority (j := 1) (nd 2) hauth, hpos, of_decide_eq_true hfund, hpda, hleV', hPre, hRes⟩
theorem handleDepositInsurance_gen_noWrap (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).creditInsurance h) := (marketTransfers hB hPol hNe22).creditInsurance h
theorem handleWithdrawInsurance_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).insurance h) := (marketTransfers hB hPol hNe22).insurance h
theorem handleDepositBuffer_gen_noWrap (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).creditBuffer h) := (marketTransfers hB hPol hNe22).creditBuffer h
theorem handleDepositBuffer_gen (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
      MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
        (fun m => {m with buffer := m.buffer + amount}) hCpi post) := by
  obtain ⟨b, auth, pos, link, status, signer, pre, result, -⟩ :=
    handleDepositBuffer_gen_noWrap hB hPol hNe22 h
  exact ⟨b, auth, pos, link, status, signer, pre, result⟩
theorem handleWithdrawBuffer_gen (hB : AgaveTxBounds c metas signers ix) {hCpi : VerifyCpiHandler}
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) {post : SvmState}
    (h : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).buffer h) := (marketTransfers hB hPol hNe22).buffer h
theorem handleClaimReward_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    type_of% ((marketTransfers hB hPol hNe22).reward h) := (marketTransfers hB hPol hNe22).reward h
theorem handleDepositCollateral_complete_noWrap (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      (PortfolioHeader.readBytes (b.acct 1).data).capital.toNat + amount.toNat < 2 ^ 64 := by
  unfold handleDepositCollateral at h
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at h
  obtain ⟨b, nd, h⟩ := peel_vault_prefix hB h
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hlink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  svm_step_one h
  obtain ⟨⟨⟩, t, hXfer, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, vd, ovV, fv, _, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, cd, ovC, fc, _, _, h⟩ := fieldStep (nd 0) d h
    (fun v t => Dex.read_after_add_totalCapital (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, pd, ovP, fp, hwp, _, h⟩ := fieldStep (nd 1) a h
    (fun v t => PortfolioHeader.read_after_add_capital _ _ v _ t a.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  have hsz1 : (b.acct 1).data.size = portfolioLayout.totalSize.toNat := fa.1
  have fdc := fv.trans_same fc
  have postD := d.keep (svm_codec Dex) (nd 0) fp
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdc
  dsimp only [Fin.val_zero, Fin.val_one] at postD midP vd cd pd ovV ovC ovP
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  obtain ⟨frSlots, hAuth, _, preP, hRes, hLegs⟩ := deposit_unified (svm_codec PortfolioHeader) b nd d a
    (du := fun d => {d with vaultBalance := d.vaultBalance + byteArrayReadU64 ix 1,
                            totalCapital := d.totalCapital + byteArrayReadU64 ix 1})
    (au := fun p => {p with capital := p.capital + byteArrayReadU64 ix 1}) auth hPol hNe22
    hXfer (writes_join fdc fp) (by simp [or_comm]) (by rw [postD, cd, vd]) (by
      change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [pd, midP]) (fun hPreD hCon => by
      rw [vd, hPreD] at ovC
      rw [hPreD] at ovV
      obtain ⟨hV, hC⟩ := deposit_conserves_u64 ovV (by simpa only using ovC) rfl rfl
      unfold Conserves at hCon ⊢
      dsimp only
      rw [hV, hC]
      omega)
  refine ⟨b, auth, hpos, linkKey PortfolioHeader.read PortfolioHeader.dex (j := 1) (nd 0) hlink,
    hAuth, hPre, hRes, ?_, ?_⟩
  · refine commit_legs (core_readback_slots b nd frSlots (by decide) (by decide) wa) (Nat.le_of_eq hsz1.symm)
      fun j hj => (legs_of_hdr_write (aFull := aFull) (by decide) hwp j hj).trans
        ((legs_of_clean (nd 1) (Nat.le_of_eq hsz1.symm) fdc (by decide) j hj).trans (hLegs hsz1 j hj))
  · change PortfolioHeader.read t (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1) at preP
    rw [midP, preP] at ovP
    rwa [show PortfolioHeader.readBytes (b.acct 1).data = PortfolioHeader.read b.sPre (b.dataPtr 1) from hPre.stRead]
theorem handleDepositCollateral_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 3 5 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
        (fun p => {p with capital := p.capital + amount}) hCpi post ∧
      (∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧ ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) := by
  obtain ⟨b, auth, pos, link, authority, pre, post, legs, _⟩ :=
    handleDepositCollateral_complete_noWrap hB hPol hNe22 h
  exact ⟨b, auth, pos, link, authority, pre, post, legs⟩
/-- Op 6 credits the depositing portfolio, the capital bucket, and the vault. -/
theorem handleDepositCollateral_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      Authorization b vaultSlots ∧ 0 < amount ∧ (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 ∧
      (StandardTransfer b 3 5 4 → VaultPost (svm_codec PortfolioHeader) b 3 5 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount})
          (fun p => {p with capital := p.capital + amount}) post) := by
  obtain ⟨b, auth, pos, link, _, _, facts, _⟩ := handleDepositCollateral_complete hB hPol hNe22 h
  exact ⟨b, auth, pos, link,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.destination.1)⟩
theorem handleWithdrawCollateral_complete (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ 0 < amount ∧ amount ≤ p.capital ∧ (b.key 5 ∉ signers → ∃ bump : UInt8,
        pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key 5)) ∧
      amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
      PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO ∧
      VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount
        (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
        (fun p => {p with capital := p.capital - amount}) hCpi post ∧
      (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) ∧
      p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 := by
  replace h := (bind_ok_iff ..).mp h
  rcases h with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, hp, h⟩
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi) (progId := pid) hB rfl hp
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨sig, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, fd, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aFull, fa, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a := portfolioHeaderSlot aFull
  obtain ⟨hLink, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨hOwner, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨auth, h⟩ := checkedTransfer nd vaultSlots sig (by decide) h
  obtain ⟨hpos, h⟩ := checkedAmount b (of_decide_eq_true len) h
  obtain ⟨fresh, prep, _, hSpLo, hSpHi, hCpiF, hCalF, hPrivF, hfresh, h⟩ := withdraw_fresh aFull.span h
  have hPre := pre_gen (svm_codec PortfolioHeader) nd d a fd fa
  let amount := byteArrayReadU64 ix 1
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges fresh := ⟨hPol, hCpiF, hCalF, hPrivF, hSpLo, hSpHi⟩
  have preP := empty_frame_read (svm_codec PortfolioHeader) prep a.span
  have preD := empty_frame_read (svm_codec Dex) prep d.span
  dsimp only [Fin.val_zero, Fin.val_one] at preP preD
  obtain ⟨sp, hcap, hmargin, hpPost, signer, fp, hpWrite, h⟩ := withdrawCollateral_margin_check b nd a signer preP h
  obtain ⟨sc, s4, ca, leD, va, leV, signer, fdv, h⟩ := withdrawCollateral_dex_fields b nd d signer h
  svm_peel_body h
  have fwCpi : MemStackOr fresh s4 (TxCommitFrame.dirtyData b [1, 0]) := writes_join fp fdv
  have fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (fwCpi x hnot).trans (prep x fun hOr => hOr.elim (hnot ∘ Or.inl) fun ⟨_, hi, _⟩ => by simp at hi)
  have midD := d.keep (svm_codec Dex) (nd 0) fp
  have midP := a.keep (svm_codec PortfolioHeader) (nd 1) fdv
  dsimp only [Fin.val_zero, Fin.val_one] at midD midP hpPost
  have hleV' : amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat := by
    simpa only [hPre.dexRead, ca, midD, preD] using leV
  have fit := Nat.le_of_eq hPre.stSize.symm
  have hLegsPre : SameLegs b b.sPre s4 := fun j hj => (legs_of_clean (nd 1) fit fdv (by decide) j hj).trans
    ((legs_of_hdr_write (aFull := aFull) (by decide) hpWrite j hj).trans
      (legs_of_clean (nd 1) fit prep (by decide) j hj))
  have hConStep (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0))) : Conserves
      { Dex.read b.sPre (b.dataPtr 0) with
        vaultBalance := (Dex.read b.sPre (b.dataPtr 0)).vaultBalance - byteArrayReadU64 ix 1,
        totalCapital := (Dex.read b.sPre (b.dataPtr 0)).totalCapital - byteArrayReadU64 ix 1 } := by
    rw [ca, midD, preD] at leV
    rw [midD, preD] at leD
    dsimp only at leV
    obtain ⟨hV, hC⟩ := withdraw_conserves_u64 leV leD rfl rfl
    unfold Conserves at hCon ⊢
    dsimp only
    rw [hV, hC]
    omega
  rcases auth.tokenProgram with hTok | hTok22
  · obtain ⟨eff, hpda⟩ := transfer_effect_signed b nd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide)
      hTok fw (by decide) (by decide) signer h
    have postD := xfer_keeps_state (svm_codec Dex) nd eff d (by decide) (by decide)
    have postP := xfer_keeps_state (svm_codec PortfolioHeader) nd eff a (by decide) (by decide)
    dsimp only [Fin.val_zero, Fin.val_one] at postD postP
    have frameAll := withdraw_frame b eff fw (by decide)
    refine ⟨b, auth, hpos, hcap, pda_from_dex_key (nd 0) fw hpda, hleV', hPre, ?_, ?_,
      linkKey PortfolioHeader.read PortfolioHeader.dex (j := 1) (nd 0) hLink,
      linkKey PortfolioHeader.read PortfolioHeader.owner (j := 1) (nd 2) hOwner, hmargin, hfresh⟩
    · refine finalizeGen (svm_codec PortfolioHeader) b nd d a hTok eff (by decide) (by decide) frameAll
        (fun _ _ => rfl) (fun _ _ => rfl) (by rw [postD, va, ca, midD, preD]) ?_ hConStep
      change PortfolioHeader.read post (b.dataPtr 1) = _
      rw [postP, midP, hpPost, preP]
    · exact commit_legs (core_readback_slots b nd (frameGen_to_slots b nd frameAll) (by decide) (by decide) a.writable)
        fit fun j hj => (legs_of_transfer nd fit eff (by decide) (by decide) j hj).trans (hLegsPre j hj)
  · obtain ⟨hpda, hRes, hLegs⟩ := withdrawCollateral_tok22_res b nd d a hTok22 hPol hNe22 signer fw
      (du := fun d => {d with vaultBalance := d.vaultBalance - byteArrayReadU64 ix 1,
                              totalCapital := d.totalCapital - byteArrayReadU64 ix 1})
      (pu := fun p => {p with capital := p.capital - byteArrayReadU64 ix 1})
      preD preP (midP.trans hpPost) (by rw [va, ca, midD]) hConStep fit hLegsPre h
    exact ⟨b, auth, hpos, hcap, hpda, hleV', hPre, hRes, hLegs,
      linkKey PortfolioHeader.read PortfolioHeader.dex (j := 1) (nd 0) hLink,
      linkKey PortfolioHeader.read PortfolioHeader.owner (j := 1) (nd 2) hOwner, hmargin, hfresh⟩
/-- Op 7 checks all open legs with the entire parsed trailing account list before debiting capital. -/
theorem handleWithdrawCollateral_spec (hB : AgaveTxBounds c metas signers ix)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid,
      let amount := byteArrayReadU64 ix 1
      let p := PortfolioHeader.read b.sPre (b.dataPtr 1)
      let count := UInt64.ofNat (b.specs.length - 7)
      let start := if count > 0 then nthCursorAt ACC_MEM_LO b.specs 7 else 0
      Authorization b vaultSlots ∧ p.dex = b.key 0 ∧ p.owner = b.key 2 ∧ 0 < amount ∧ amount ≤ p.capital ∧
      p.totalIm.toNat ≤ p.capital.toNat - amount.toNat + p.totalLockedMm.toNat ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ (StandardTransfer b 5 3 4 →
        VaultPost (svm_codec PortfolioHeader) b 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount})
          (fun p => {p with capital := p.capital - amount}) post) := by
  obtain ⟨b, auth, pos, funded, _, _, _, facts, _, link, owner, margin, fresh⟩ :=
    handleWithdrawCollateral_complete hB hPol hNe22 h
  exact ⟨b, auth, link, owner, pos, funded, margin, fresh,
    fun hStd => facts.2 (auth.vaultOwner.symm.trans hStd.source.1)⟩
end Percolator.Verify.TypedVaultSpecs
