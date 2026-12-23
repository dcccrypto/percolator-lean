import Percolator.Verify.TypedToken2022InitFixture
import Percolator.Verify.TypedVaultSpecs
import Percolator.Core.SimpleOps
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.StructUpdateAuto
import LeanSVM.Verify.Token2022Specs
import Percolator.Verify.TypedToken2022Guard
namespace Percolator.Verify.TypedSimpleSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel LeanSVM.Verify.FrameAuto
open PeelFrameAuto WireAuto.CpiBufAuto Percolator.TypedAccounts Percolator.Core.SimpleOps TypedToken2022Guard
open TypedChainComposition (IsDexAcct IsMktAcct mktOf dexOf)
def Conserved (d : Dex) : Prop := d.totalCapital.toNat + d.totalInsurance.toNat + d.totalResidual.toNat +
    d.totalRewards.toNat + d.totalBuffer.toNat = d.vaultBalance.toNat
abbrev zeroDex := Dex.readBytes ByteArray.empty
abbrev zeroMarket := Market.readBytes ByteArray.empty
abbrev zeroHeader := PortfolioHeader.readBytes ByteArray.empty
abbrev zeroLeg := Leg.readBytes ByteArray.empty
local elab "simplePrivate% " id:ident : term =>
  pure (Lean.mkConst (Lean.mkPrivateNameCore `Percolator.Core.SimpleOps (`Percolator.Core.SimpleOps ++ id.getId)))
section Helpers
variable {c : Chain} {m : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {p : Pubkey} {k : Nat}
theorem clock {s t : SvmState} {slot : UInt64} (hLo : 41 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : Core.Kernels.getClockSlot s = .ok slot t) :
    slot = s.slot ∧ MemStackOr s t (fun _ => False) ∧ t.stackSp = s.stackSp - 40 := by
  obtain ⟨rfl, -, hSp, hOut, -⟩ := DoStep.do_getSlot_ok hLo hHi ((TypedVaultSpecs.kernel_getClock_iff ..).mp h)
  exact ⟨rfl, fun x hx => hOut x (fun h => hx (Or.inl h)), hSp⟩
theorem freshChecked (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {hCpi : VerifyCpiHandler}
    {size : UInt64} (min4 : 4 ≤ size.toNat) {err : UInt64} {t : SvmState} (h : (AccountView.requireWritable
    (b.slotPtr i.val) >>= fun _ => checkOwned (b.slotPtr i.val) b.progIdPtr size >>= fun _ => checkUninitErr
    (b.slotPtr i.val) err >>= fun _ => AccountView.lamports (b.slotPtr i.val) >>= fun lam =>
    SolanaM.require (lam != 0) Err.accountNotRentExempt) (b.sPreCpi hCpi) = .ok () t) : t = b.sPreCpi hCpi ∧ metaIsWritable m (b.key i) = true ∧
    ∃ a, c.accts (b.key i) = some a ∧ a.owner = p ∧ a.data.size = size.toNat ∧ byteArrayReadU32 a.data 0 = 0 ∧
      SpanValid (b.dataPtr i.val) size := by
  obtain ⟨writable, h⟩ := bind_checkWritable_ok h
  obtain ⟨⟨owner, len⟩, h⟩ := bind_checkOwned_ok h
  obtain ⟨⟨⟩, _, uninit, funded⟩ := (bind_ok_iff ..).mp h
  obtain rfl := pureM_checkUninitErr _ _ _ _ _ uninit
  obtain rfl := (PureM.bind (PureM.lamports _) fun _ => PureM.require _ _) _ _ _ funded
  have check := bind_checkUninitErr_ok (f := fun _ => pure ()) (r := ()) ((bind_ok_iff ..).mpr ⟨(), _, uninit, rfl⟩)
  obtain ⟨a, ha, ho, hs, hm, hv⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) nd min4
    (fun _ _ => rfl) (owner.trans b.lift_progId) len check.1
  exact ⟨rfl, (ConstructiveChainAuto.slotFacts b i.isLt nd).writable.mp writable, a, ha, ho, hs, hm, hv⟩
theorem fresh (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {size : UInt64}
    (minSize : 4 ≤ size.toNat) {t : SvmState}
    (h : (simplePrivate% checkFreshAccount) (b.slotPtr i.val) b.progIdPtr size b.sPre = .ok () t) :
    t = b.sPre ∧ metaIsWritable m (b.key i) = true ∧
      ∃ a, c.accts (b.key i) = some a ∧ a.owner = p ∧ a.data.size = size.toNat ∧ SpanValid (b.dataPtr i.val) size := by
  obtain ⟨same, writable, a, ha, own, sz, _, valid⟩ := freshChecked (hCpi := defaultCpiHandler) b nd minSize h
  exact ⟨same, writable, a, ha, own, sz, valid⟩
private theorem via {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩
private theorem accountEq (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct}
    (ha : c.accts (b.key i) = some a) : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
private theorem acctFit (b : TxSlotBundle c m sg ix p k) {i : Fin k} {a : ChainAcct} {sz : UInt64}
    (ha : c.accts (b.key i) = some a) (hs : a.data.size = sz.toNat) : sz.toNat ≤ (b.acct i).data.size :=
  (accountEq b ha).symm ▸ hs ▸ Nat.le_refl _
private theorem slotDirty (b : TxSlotBundle c m sg ix p k) {i : Fin k} (nd : b.nonDup i = true) {sz : UInt64}
    {dirty : List Nat} (hi : i.val ∈ dirty) (hs : sz.toNat ≤ (b.acct i).data.size) {x : UInt64}
    (hx : inSpan (b.dataPtr i.val) sz x) : b.inDirtyDataSlots dirty x :=
  ⟨i, hi, nd, hx.1, Nat.lt_of_lt_of_le hx.2 (Nat.add_le_add_left (Nat.le_trans hs (Nat.le_add_right _ _)) _)⟩
private theorem frameCommit1 (b : TxSlotBundle c m sg ix p k) (i : Fin k) (nd : b.nonDup i = true) {sz : UInt64}
    (hsz : sz.toNat ≤ (b.acct i).data.size) {t : SvmState} (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    MemStackOr b.sPre t (b.inDirtyDataSlots [i.val]) ∧ ∀ key, key ≠ b.key i →
      (c.accts key = none → metaIsWritable m key = false) → (commitTx c m sg t).accts key = c.accts key :=
  let frame := fr.weaken fun _ hx => slotDirty b nd (List.mem_singleton_self _) hsz hx
  ⟨frame, fun _ hne => b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) fun _ _ he hm =>
      hne (he.symm.trans (congrArg b.key (Fin.ext (List.mem_singleton.mp hm))))⟩
theorem fieldWithin {s t : SvmState} {base size off width : UInt64} (hv : SpanValid base size)
    (fit : off.toNat + width.toNat ≤ size.toNat) (h : StructMemWrites base [⟨off, width⟩] s t) :
    MemStackOr s t (inSpan base size) := MemStackOr.weaken (fun _ => Core.Kernels.Specs.inFieldSpans_inSpan hv
    (fun _ member => List.mem_singleton.mp member ▸ fit)) h
private theorem keyAfter (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (ni : b.nonDup i = true)
    (nj : b.nonDup j = true) {sz : UInt64} (hsz : sz.toNat ≤ (b.acct i).data.size) {t : SvmState}
    (fr : MemStackOr b.sPre t (inSpan (b.dataPtr i.val) sz)) :
    readPubkey t (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := (b.slot_hdr_info_of_unchanged nj
  (b.hdr_unchanged_of_inDirtyDataSlots (fr.weaken fun _ hx => slotDirty b ni (List.mem_singleton_self _) hsz hx) nj)).1
private theorem do_if_same {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α} {k : α → SolanaM β}
    {s t : SvmState} {r : β} (hm : PureM act) (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) :
    ∃ v, k v s = .ok r t := by
  obtain ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  by_cases hc : c
  · exact ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  · exact ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩
private theorem peelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64} {k : SolanaM α}
    {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ => Core.Kernels.pubkeyIsZero p >>=
      fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) : k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h
theorem dataKeyDisj {c m sg ix p k} (b : TxSlotBundle c m sg ix p k) {i j : Fin k} (hne : j ≠ i)
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) {sz : Ptr} (fit : sz.toNat ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val) sz (AccountView.keyPtr (b.slotPtr j.val)) 32 := FrameAuto.slots_disjoint
  (FrameAuto.slot_data_span ni (Nat.le_trans fit (Nat.le_add_right _ _))) (FrameAuto.slot_subspan nj
    (by simp [FrameAuto.slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])) (Ne.symm hne) ni nj
theorem pureFunding (cfg : UInt64) : PureM (Core.Kernels.checkFundingCfg cfg) :=
  PureM.ite _ (fun _ => PureM.require _ _) (fun _ => PureM.pure _)
private instance (cfg : UInt64) : PureOp (Core.Kernels.checkFundingCfg cfg) := ⟨pureFunding cfg⟩
private theorem wSpan_inSpan {m sz o : UInt64} {n : Nat} (hv : SpanValid m sz)
    (h : o.toNat + n ≤ sz.toNat) {x : Ptr} (hx : WSpan (m + o) n x) : inSpan m sz x :=
  let hnw := u64_add_toNat_noWrap (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by omega : o.toNat ≤ sz.toNat) _) hv.2)
  let hle := hnw.symm ▸ (Nat.add_assoc _ o.toNat n).symm ▸ Nat.add_le_add_left h _
  let h2 := (WSpan.iff_inSpanNat (Nat.le_of_lt (Nat.lt_of_le_of_lt hle hv.2))).mp hx
  ⟨Nat.le_trans (Nat.le_add_right _ _) (hnw ▸ h2.1), Nat.lt_of_lt_of_le h2.2 hle⟩
end Helpers
/-- Op 14 is permissionless and changes exactly the market's status. -/
theorem startWindDown_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : StartWindDownAccs.Bundle c metas signers ix p, let pre := Market.readBytes b.mktAcct.data
      pre.status = STATUS_ACTIVE ∧
      (if b.tx.sPre.slot ≥ pre.lastOracleSlot then b.tx.sPre.slot - pre.lastOracleSlot else 0) >
        pre.maxStaleness ∧ (∃ a, (commitTx c metas signers t).accts b.mktKey = some a ∧
        a.owner = p ∧ a.data.size = Market.size.toNat ∧
        Market.readBytes a.data = {pre with status := STATUS_WINDDOWN}) ∧
      ∀ key, key ≠ b.mktKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : StartWindDownAccs.Bundle c metas signers ix p, MemStackOr b.tx.sPre t (inSpan b.mktData Market.size)) := by
  obtain ⟨⟨_, _, _⟩, _, ⟨rfl, b, rfl, rfl, rfl⟩, run⟩ := via run (StartWindDownAccs.unpack_sound bounds)
  dsimp only at run
  svm_peel_all run
  obtain ⟨_, w, ⟨rfl, hClock, _⟩, run⟩ := via run (clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _))
  svm_peel_all run
  obtain ⟨after, writes⟩ := Market.read_after_set_status _ _ _ _ b.mkt_spanValid run
  have fit := acctFit b.tx b.mkt_some b.mkt_size
  have touched := hClock.stack_then (fieldWithin b.mkt_spanValid (by decide) writes)
  obtain ⟨frame, hUnt⟩ := frameCommit1 b.tx ⟨0, by decide⟩ (b.allNonDup 0) fit touched
  have readPre : Market.readBytes b.mktAcct.data = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx b.mkt_some ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) fit
  have readClock : Market.read w (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr b.mkt_spanValid hClock (fun _ _ h => h.elim)
  obtain ⟨a, ha, hOwn, hSz, _, readPost⟩ :=
    Market.readBytes_commitTx b.tx rfl frame (b.allNonDup 0) b.mkt_some (b.mkt_size ▸ Nat.le_refl _) b.mkt_writable
  exact ⟨⟨b, readPre.symm ▸ ‹(Market.read b.tx.sPre (b.tx.dataPtr 0)).status = STATUS_ACTIVE›, by rwa [readPre,
    ← readClock], ⟨a, ha, hOwn.trans b.mkt_owner, hSz.trans (b.mkt_size.trans (congrArg UInt64.toNat
      market_offsets_rfl.1.symm)), readPost.trans (after.trans (by rw [readClock, ← readPre]))⟩, hUnt⟩,
    fun _ => touched⟩
theorem handleStartWindDown_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((startWindDown_effect bounds run).1) := (startWindDown_effect bounds run).1
/-- Op 5 pins the owner and DEX, clears every header field and all eight leg records. -/
theorem initPortfolio_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, b.ownerKey ∈ signers ∧
      (∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
        a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧ PortfolioHeader.readBytes a.data =
          {zeroHeader with magic := MAGIC_PORTFOLIO, dex := b.dexKey, owner := b.ownerKey} ∧
        ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = zeroLeg) ∧
      ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
        (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : Lifecycle.InitPortfolioAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
      old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = 0 ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size)) := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitPortfolioAccs.unpack_sound bounds unpack
  obtain ⟨⟨⟩, _, checkDex, run⟩ := (bind_ok_iff ..).mp run
  let f : Fin 3 := 1
  have nd := b.allNonDup
  obtain ⟨rfl, _, _, _, _, _, _⟩ := b.tx.lift_checkOwnedMagic (nd 0) (by decide) checkDex
  obtain ⟨⟨⟩, _, checkPfl, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, writable, old, hOld, hProg, size, hMagic, hv⟩ :=
    freshChecked (hCpi := defaultCpiHandler) b.tx (nd f) (by decide) checkPfl
  have hs := acctFit b.tx hOld size
  have arr := portfolioLayout.frame_of_spanValid hv
  have hh := portfolioLayout.hdr_spanValid arr
  obtain ⟨⟨⟩, s0, zero, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s1, magic, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s2, dex, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, _, z8, _, z32, z64, zKey⟩ := zeroInit_all_zero_fields _ _ hv (by decide) zero
  have hzHdr : PortfolioHeader.read s0 (b.tx.dataPtr f.val) = zeroHeader := by
    unfold PortfolioHeader.read zeroHeader PortfolioHeader.readBytes
    simp (discharger := decide) only [z8, z32, z64, zKey]
    rfl
  obtain ⟨m1, w1⟩ := PortfolioHeader.read_after_set_magic _ _ _ _ hh magic
  have dd := b.tx.data_disj_keyPtr (nd f) (nd 0) (off := PortfolioHeader.dexOff) (Nat.le_trans (by decide) hs)
  obtain ⟨m2, w2⟩ := PortfolioHeader.read_after_copy_dex _ _ _ _ hh dd.1 dd.2 dex
  have od := b.tx.data_disj_keyPtr (nd f) (nd 2) (off := PortfolioHeader.ownerOff) (Nat.le_trans (by decide) hs)
  obtain ⟨m3, w3⟩ := PortfolioHeader.read_after_copy_owner _ _ _ _ hh od.1 od.2 run
  have a1 := (zeroWords_memStackOr_span hv (by decide) zero).trans_same (fieldWithin hv (by decide) w1)
  have a2 := a1.trans_same (fieldWithin hv (by decide) w2)
  rw [m2, m1, hzHdr, keyAfter b.tx (nd f) (nd 0) hs a1, keyAfter b.tx (nd f) (nd 2) hs a2] at m3
  obtain ⟨frame, hUnt⟩ := frameCommit1 b.tx f (nd f) hs (a2.trans_same (fieldWithin hv (by decide) w3))
  obtain ⟨a, ha, hOwn, hSz, _, hdr, slots, _⟩ := portfolioLayout.readBytes_commitTx b.tx rfl frame (nd f) hOld
    (Nat.le_of_eq (size.trans (by decide)).symm) writable
  have fH := ((fieldWithin hh (by decide) w1).trans_same (fieldWithin hh (by decide) w2)).trans_same
    (fieldWithin hh (by decide) w3)
  refine ⟨⟨b, b.owner_signer, ⟨a, ha, hOwn.trans hProg,
    hSz.trans (size.trans (congrArg UInt64.toNat portfolioLayout_totalSize.symm)), hdr.trans m3, fun j hj => ?_⟩, hUnt⟩,
    fun _ => ⟨old, hOld, size, hMagic, a2.trans_same (fieldWithin hv (by decide) w3)⟩⟩
  have hm := (by decide : ∀ j < 8, (UInt64.ofNat j * 104).toNat = j * 104) j hj
  have fit (o : UInt64) (w : Nat) (hf : o.toNat + w ≤ 104) : (144 + (UInt64.ofNat j * 104 + o)).toNat + w ≤ 976 := by
    have h144 : (144 : UInt64).toNat = 144 := rfl
    have ha := u64_add_toNat_noWrap (a := UInt64.ofNat j * 104) (b := o) (by omega)
    rw [u64_add_toNat_noWrap (a := 144) (b := UInt64.ofNat j * 104 + o) (by omega), ha, hm, h144]
    omega
  refine (slots j hj).trans ((Leg.read_eq_of_memStackOr (portfolioLayout.slot_spanValid arr (by rwa
    [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) fH (fun _ hS hH => not_inSpan_of_spansDisjoint
      (portfolioLayout.hdr_disj_slot arr (by rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])) hS hH)).trans ?_)
  change Leg.read s0 (b.tx.dataPtr f.val + 144 + UInt64.ofNat j * 104) = zeroLeg
  unfold Leg.read zeroLeg Leg.readBytes
  simp (discharger := decide) only [UInt64.add_assoc, fun o hf => z8 (144 + (UInt64.ofNat j * 104 + o)) (fit o 1 hf),
    fun o hf => z64 (144 + (UInt64.ofNat j * 104 + o)) (fit o 8 hf), fun o hf =>
      zKey (144 + (UInt64.ofNat j * 104 + o)) (fit o 32 hf)]
  rfl
theorem handleInitPortfolio_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((initPortfolio_effect bounds run).1) := (initPortfolio_effect bounds run).1
/-- Op 22 preserves every other header field and every leg. -/
theorem setPortfolioMatcher_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
        (PortfolioHeader.readBytes old.data).owner = b.ownerKey ∧ b.ownerKey ∈ signers ∧
        ∃ a, (commitTx c metas signers t).accts b.pflKey = some a ∧
          a.owner = p ∧ a.data.size = portfolioLayout.totalSize.toNat ∧
          PortfolioHeader.readBytes a.data = {PortfolioHeader.readBytes old.data with
            matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
          portfolioLayout.slotListBytes a.data = portfolioLayout.slotListBytes old.data ∧
          ∀ key, key ≠ b.pflKey → (c.accts key = none → metaIsWritable metas key = false) →
            (commitTx c metas signers t).accts key = c.accts key) ∧
    (∀ b : Lifecycle.SetPortfolioMatcherBaseAccs.Bundle c metas signers ix p, ∃ old, c.accts b.pflKey = some old ∧
      old.owner = p ∧ old.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 old.data 0 = MAGIC_PORTFOLIO ∧ MemStackOr b.tx.sPre t (inSpan b.pflData PflOff.size)) := by
  obtain ⟨⟨_, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.SetPortfolioMatcherBaseAccs.unpack_sound bounds unpack
  have nd0 := b.allNonDup 0
  obtain ⟨⟨⟩, _, ⟨writable, rfl⟩, run⟩ := via run (b.tx.lift_checkWritable nd0)
  obtain ⟨⟨⟩, _, ⟨rfl, old, hold, hProg, size, hMagic, hv⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic nd0 (by decide))
  obtain ⟨⟨⟩, _, ⟨auth, rfl⟩, run⟩ := via run (PortfolioHeader.require_owner_ok_iff ..).mp
  have sz := acctFit b.tx hold size
  have readPre : PortfolioHeader.readBytes old.data = PortfolioHeader.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx hold ▸ PortfolioHeader.readBytes_eq_read_pre b.tx nd0 (Nat.le_trans (by decide) sz)
  have hk1 := b.tx.lift_read_keyPtr (i := (1 : Fin 2)) (b.allNonDup 1)
  obtain ⟨count, _, getCount, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hc, rfl⟩ := (rawLoadU64_ok_iff ..).mp (getCount : rawLoadU64 ACC_MEM_LO b.tx.sPre = _)
  have countLen : count.toNat = metas.length := by
    rw [hc, b.tx.validInput.numAccsEq, TxSlotBundle.specs, txAccSpecs_length,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounds.1 (by decide))]
  have hh : SpanValid (b.tx.dataPtr 0) PortfolioHeader.size :=
    portfolioLayout.hdr_spanValid (portfolioLayout.frame_of_spanValid hv)
  suffices res : PortfolioHeader.read t (b.tx.dataPtr 0) = {PortfolioHeader.readBytes old.data with
      matcherCtx := (metas[2]?).map TxAccMeta.key |>.getD Pubkey.zero} ∧
      StructMemWrites (b.tx.dataPtr 0) [⟨PortfolioHeader.matcherCtxOff, 32⟩] b.tx.sPre t by
    obtain ⟨frame, hUnt⟩ := frameCommit1 b.tx ⟨0, by decide⟩ nd0 sz (fieldWithin hv (by decide) res.2)
    obtain ⟨a, ha, hOwn, hSz, _, ar, _, legs⟩ := portfolioLayout.readBytes_commitTx b.tx rfl frame nd0 hold
      (Nat.le_of_eq (size.trans (by decide)).symm) writable
    exact ⟨⟨b, old, hold, readPre ▸ auth.trans hk1, b.owner_signer, a, ha, hOwn.trans hProg, hSz.trans (size.trans
      (congrArg UInt64.toNat portfolioLayout_totalSize.symm)), ar.trans res.1, legs.trans ((accountEq b.tx hold ▸
        (portfolioLayout.readBytes_pre b.tx nd0 sz).2.2) ▸ portfolioLayout.slotList_after_header_write
        (portfolioLayout.frame_of_spanValid hv) (fun _ hg => (List.mem_singleton.mp hg) ▸ by decide) res.2), hUnt⟩,
      fun _ => ⟨old, hold, hProg, size, hMagic, fieldWithin hv (by decide) res.2⟩⟩
  split at run
  · rename_i bindMatcher
    have h3 : 3 ≤ metas.length := countLen ▸ UInt64.le_iff_toNat_le.mp bindMatcher
    let bx := mkCanonBundle (progId := p) bounds h3
    obtain ⟨_, _, cursor, run⟩ := (bind_ok_iff ..).mp run
    change AccountView.nextCursor (bx.slotPtr 1) bx.sPre = .ok _ _ at cursor
    rw [bx.nextCursor_at (i := 1) (by omega)] at cursor
    cases cursor
    obtain ⟨nonDup, run⟩ := Verify.bind_require_ok run
    have ndj := (lift_requireNonDup_canon bounds h3 2
      (progId := p) ((requireNonDup_ok_iff _ PErr.aliasedAccounts _ _).mpr ⟨beq_iff_eq.mp nonDup, rfl⟩)).2
    have ndf : bx.nonDup 0 = true := congrArg (!·) (b.tx.hNonDup 0 nd0)
    obtain ⟨disj, nw⟩ := bx.data_disj_keyPtr ndf ndj
      (off := PortfolioHeader.matcherCtxOff) (Nat.le_trans (by decide) sz)
    obtain ⟨readPost, writes⟩ := PortfolioHeader.read_after_copy_matcherCtx _ _ _ _ hh disj nw run
    have hK2 : readPubkey bx.sPre (AccountView.keyPtr (bx.slotPtr (2 : Fin 3).val)) =
        (metas[2]?.map TxAccMeta.key).getD Pubkey.zero := (bx.lift_read_keyPtr ndj).trans
      (by simp [TxSlotBundle.key, TxSlotBundle.accMeta, List.getElem?_eq_getElem (show 2 < metas.length by omega)])
    exact ⟨readPost.trans (by rw [hK2, show bx.sPre = b.tx.sPre from rfl, ← readPre]), writes⟩
  · rename_i clearMatcher
    have h2 : metas.length ≤ 2 :=
      countLen ▸ Nat.le_of_lt_succ (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp clearMatcher))
    obtain ⟨w, _, _, _, _, _, _, _, z⟩ := zeroInit_all_zero_fields _ 32
      (hh.subspan (off := PortfolioHeader.matcherCtxOff) (subSz := 32) (by decide)) (by decide) run
    have writes : StructMemWrites (b.tx.dataPtr 0) [⟨PortfolioHeader.matcherCtxOff, 32⟩] b.tx.sPre t :=
      MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => by
        cases List.mem_singleton.mp hg
        exact ⟨_, List.mem_singleton.mpr rfl, by simpa only [inFieldSpan, u64_add_0] using hx⟩) w
    have zk : readPubkey t (b.tx.dataPtr 0 + PortfolioHeader.matcherCtxOff) = Pubkey.zero := by
      simpa only [u64_add_0] using z 0 (by decide)
    rw [List.getElem?_eq_none (by omega), readPre]
    exact ⟨(by svm_struct_congr using [writes, zk, hh] : PortfolioHeader.read t (b.tx.dataPtr 0) =
      {PortfolioHeader.read b.tx.sPre (b.tx.dataPtr 0) with matcherCtx := Pubkey.zero}), writes⟩
theorem handleSetPortfolioMatcher_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((setPortfolioMatcher_effect bounds run).1) := (setPortfolioMatcher_effect bounds run).1
/-- Supply the sweep proof with an unused portfolio span below the serialized accounts. -/
private theorem resolveFrame {d m : Ptr} (vd : SpanValid d Dex.size) (vm : SpanValid m Market.size)
    (hd : ACC_MEM_LO.toNat ≤ d.toNat) (hm : ACC_MEM_LO.toNat ≤ m.toNat)
    (sep : spansDisjoint d Dex.size m Market.size) : Core.Kernels.Specs.PFrame d m STACK_MEM_HI := by
  have gap : STACK_MEM_HI.toNat + PflOff.size.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine ⟨vd, vm, ⟨Nat.le_refl _, by decide⟩, sep, Or.inr (Nat.le_trans gap hd), Or.inr (Nat.le_trans gap hm)⟩
theorem resolveMarket_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p,
      ∃ d m, c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧
        let before := Market.readBytes m.data
        before.dex = b.dexKey ∧ before.status = STATUS_WINDDOWN ∧
        before.oiLong = 0 ∧ before.oiShort = 0 ∧ before.rawBasisLong = 0 ∧
        before.rawBasisShort = 0 ∧ before.activeLegs = 0 ∧ (before.totalPosPnl ≠ 0 →
          ∃ d' m', (commitTx c metas signers t).accts b.dexKey = some d' ∧
            (commitTx c metas signers t).accts b.mktKey = some m' ∧ Dex.readBytes d'.data = Dex.readBytes d.data ∧
            Market.readBytes m'.data = { before with
              status := STATUS_RESOLVED
              resolvedNum := min before.realizedPool before.totalPosPnl
              resolvedDen := before.totalPosPnl
              insFronted := 0 })) ∧
    (∃ (b : Lifecycle.ResolveMarketAccs.Bundle c metas signers ix p) (d m : ChainAcct) (mid : SvmState),
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧ IsDexAcct p d ∧ IsMktAcct p m ∧
      (mktOf m).dex = b.dexKey ∧ Core.Kernels.Specs.PFrame b.dexData b.mktData STACK_MEM_HI ∧
      MemStackOr b.tx.sPre mid (inSpan b.mktData Market.size) ∧ Dex.read mid b.dexData = dexOf d ∧
      Market.read mid b.mktData = {mktOf m with
        status := STATUS_RESOLVED, insFronted := 0
        resolvedNum := min (mktOf m).realizedPool (mktOf m).totalPosPnl, resolvedDen := (mktOf m).totalPosPnl} ∧
      Core.Kernels.sweepResolvedDust b.dexData b.mktData mid = .ok () t) := by
  obtain ⟨⟨_, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.ResolveMarketAccs.unpack_sound bounds unpack
  have ⟨ni, nj⟩ := (⟨b.allNonDup 0, b.allNonDup 1⟩ : _ ∧ _)
  obtain ⟨⟨⟩, _, ⟨rfl, d, hd, od, sd, md, vd⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic ni (by decide))
  obtain ⟨⟨⟩, _, ⟨rfl, m, hm, om, sm, mm, vm⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic nj (by decide))
  have dp : Dex.readBytes d.data = Dex.read b.tx.sPre b.dexData :=
    accountEq b.tx (i := ⟨0, by decide⟩) hd ▸ Dex.readBytes_eq_read_pre b.tx ni (acctFit b.tx hd sd)
  have mp : Market.readBytes m.data = Market.read b.tx.sPre b.mktData :=
    accountEq b.tx (i := ⟨1, by decide⟩) hm ▸ Market.readBytes_eq_read_pre b.tx nj (acctFit b.tx hm sm)
  obtain ⟨⟨⟩, _, ⟨mdl, rfl⟩, run⟩ := via run (Market.require_dex_ok_iff _ _ _ _ _).mp
  iterate 4 svm_peel_step run
  obtain ⟨⟨⟨⟨hl, hs⟩, hrl⟩, hrs⟩, hal⟩ := ‹(((b.tx.sPre.readU64 (AccountView.dataPtr (b.tx.slotPtr 1) +
    Market.oiLongOff) = 0 ∧ _) ∧ _) ∧ _) ∧ _›
  svm_symexec run 4
  have vmM : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  have beforeSweep : MemStackOr b.tx.sPre s₄ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size) :=
    by svm_frame_close
  have minEq (x y : UInt64) : (if x < y then x else y) = min x y :=
    UInt64.toNat_inj.mp ((Core.Kernels.Specs.minU_toNat x y).trans (UInt64ArithAuto.toNat_min x y).symm)
  have upd : Market.read s₄ b.mktData = { Market.readBytes m.data with
      resolvedNum := min (Market.readBytes m.data).realizedPool (Market.readBytes m.data).totalPosPnl
      resolvedDen := (Market.readBytes m.data).totalPosPnl, status := STATUS_RESOLVED, insFronted := 0 } := by
    rw [mp, ← minEq, show b.mktData = AccountView.dataPtr (b.tx.slotPtr 1) from rfl]
    svm_struct_update
  have disj := b.tx.lift_disj_data (by decide : (0 : Fin 2) ≠ 1) ni nj (acctFit b.tx hd sd) (acctFit b.tx hm sm)
  have dexPre := (Dex.read_eq_of_memStackOr vd beforeSweep
    (fun _ hx hy => not_inSpan_of_spansDisjoint disj hy hx)).trans dp.symm
  have above {i : Fin 2} (nd : b.tx.nonDup i = true) : ACC_MEM_LO.toNat ≤ (b.tx.dataPtr i.val).toNat :=
    Nat.le_trans (b.tx.slot_info nd).1 (FrameAuto.slot_data_span (w := 0) nd (Nat.zero_le _)).1
  have linked := (congrArg Market.dex mp).trans (mdl.trans (b.tx.lift_read_keyPtr (i := (0 : Fin 2)) ni))
  refine ⟨⟨b, d, m, hd, hm, linked, mp ▸ ‹(Market.read b.tx.sPre b.mktData).status = STATUS_WINDDOWN›,
    mp ▸ hl, mp ▸ hs, mp ▸ hrl, mp ▸ hrs, mp ▸ hal, fun hPnl => ?_⟩,
    b, d, m, s₄, hd, hm, ⟨od, sd, md⟩, ⟨om, sm, mm⟩, linked,
    resolveFrame vd vm (above (i := 0) ni) (above (i := 1) nj) disj, beforeSweep, dexPre, upd, run⟩
  have ht : t = s₄ := by
    have hg : (Market.read s₄ (AccountView.dataPtr (b.tx.slotPtr 1))).totalPosPnl ≠ 0 := upd ▸ hPnl
    obtain ⟨_, _, ⟨rfl, rfl⟩, run⟩ := via run (Market.get_totalPosPnl_ok_iff _ _ _ _).mp
    simpa only [beq_false_of_ne hg, Bool.false_eq_true, ↓reduceIte, pure_ok_iff, true_and] using run
  subst t
  have frame := beforeSweep.weaken fun _ hx => slotDirty b.tx nj (List.mem_singleton_self _) (acctFit b.tx hm sm) hx
  obtain ⟨d', hd', _, _, _, dRead⟩ := Dex.readBytes_commitTx b.tx rfl frame ni hd (sd ▸ Nat.le_refl _) b.dex_writable
  obtain ⟨m', hm', _, _, _, mRead⟩ := Market.readBytes_commitTx b.tx rfl frame nj hm (sm ▸ Nat.le_refl _) b.mkt_writable
  exact ⟨d', m', hd', hm', dRead.trans dexPre, mRead.trans upd⟩
/-- Op 16 requires a wind-down market with no OI, raw basis or active legs. -/
theorem handleResolveMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((resolveMarket_effect bounds run).1) := (resolveMarket_effect bounds run).1
private theorem sidePay_writes {m delta : UInt64} {side : Bool} {s t : SvmState}
    (room : MathSpecs.StackRoom s 24) (run : applySidePay m side delta s = .ok () t) :
    SymFrame (fun x => WSpan (m + Market.kLongOff) 8 x ∨ WSpan (m + Market.kShortOff) 8 x) s t := by
  by_cases hz : delta = 0
  · simp only [applySidePay, hz, beq_self_eq_true, ↓reduceIte] at run
    cases run
    exact SymFrame.refl _ _
  unfold applySidePay at run
  cases side
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe.weaken fun _ => Or.symm
  · svm_symexec +split run using [winnerGainK]
    all_goals exact hframe
set_option maxHeartbeats 800000 in
theorem oracle_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    (∃ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∃ old, c.accts b.mktKey = some old ∧
        let before := Market.readBytes old.data
        before.oracleAuth = b.oracleAuthKey ∧ b.oracleAuthKey ∈ signers ∧
        before.status = STATUS_ACTIVE ∧ before.lastOracleSlot < c.slot ∧
        ∃ clockState, MemStackOr b.tx.sPre clockState (fun _ => False) ∧
          let price := clockState.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1)
          let oldPrice := before.markPrice
          let distance := if price ≥ oldPrice then price - oldPrice else oldPrice - price
          let moveDen := if c.slot == before.lastOracleSlot + 1 && before.maxMoveBps > 1
            then 2 * BPS_DEN else BPS_DEN
          0 < price ∧ price ≤ MAX_PRICE ∧ (¬ (before.oiLong = 0 ∧ before.oiShort = 0 ∧
              before.rawBasisLong = 0 ∧ before.rawBasisShort = 0) →
            distance.toNat ≤ oldPrice.toNat * before.maxMoveBps.toNat / moveDen.toNat)) ∧
    (∀ b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p, ∀ old, c.accts b.mktKey = some old →
      old.owner = p ∧ old.data.size = Market.size.toNat ∧ byteArrayReadU32 old.data 0 = MAGIC_MARKET ∧
      metaIsWritable metas b.mktKey = true ∧ SpanValid b.mktData Market.size ∧
      MemStackOr b.tx.sPre t (inSpan b.mktData Market.size)) := by
  obtain ⟨⟨_, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl⟩ := Lifecycle.UpdateOracleAccs.unpack_sound bounds unpack
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨signed, run⟩ := bind_checkSigner_ok run
  obtain ⟨⟨⟩, _, ⟨wrt, rfl⟩, run⟩ := via run (b.tx.lift_checkWritable (b.allNonDup 0))
  obtain ⟨⟨⟩, _, owned, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, old, hOld, own, size, magic, hv⟩ := b.tx.lift_checkOwnedMagic (b.allNonDup 0) (by decide) owned
  obtain ⟨hAct, run⟩ := Verify.bind_require_ok run
  have pre : Market.readBytes old.data = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    accountEq b.tx hOld ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) (acctFit b.tx hOld size)
  obtain ⟨⟨⟩, _, ⟨auth, rfl⟩, run⟩ := via run (Market.require_oracleAuth_ok_iff _ _ _ _ _).mp
  obtain ⟨_, s, ⟨rfl, fr, hSpClk⟩, run⟩ := via run (clock (by decide : 41 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _))
  svm_peel_all run
  have same : Market.read s (b.tx.dataPtr 0) = Market.read b.tx.sPre (b.tx.dataPtr 0) :=
    Market.read_eq_of_memStackOr hv fr (fun _ _ h => h.elim)
  have hk1 := b.tx.lift_read_keyPtr (i := (1 : Fin 2)) (b.allNonDup 1)
  obtain ⟨pPos, pMax⟩ := ‹s.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1) > 0 ∧
    s.readU64 (afterAccsPtr ACC_MEM_LO b.tx.specs + 8 + 1) ≤ MAX_PRICE›
  have hSpS : s.stackSp.toNat = (STACK_MEM_HI - 40).toNat := congrArg UInt64.toNat hSpClk
  have writes : MemStackOr b.tx.sPre t (inSpan b.mktData Market.size) := by
    apply (fr.weaken (w2 := inSpan b.mktData Market.size) (fun _ h => h.elim)).trans_same
    svm_symexec +split run using [sidePay_writes]
    all_goals
      apply (hframe.to_memStackOr (hSpS ▸ by decide)).weaken
      svm_wall_sub
    all_goals exact fun _ => wSpan_inSpan hv (by decide)
  refine ⟨⟨b, old, hOld, pre ▸ auth.trans hk1, (b.tx.slot_info (b.allNonDup 1)).2.2.2.2.2.2.2.1.mp
    ‹b.tx.sPre.readU8 (b.tx.slotPtr 1 + ABI.accIsSignerOffset) ≠ 0›, pre ▸ beq_iff_eq.mp hAct, pre ▸ same ▸
    (‹s.readU64 (AccountView.dataPtr (b.tx.slotPtr 0) + Market.lastOracleSlotOff) < b.tx.sPre.slot› :
      (Market.read s (b.tx.dataPtr 0)).lastOracleSlot < b.tx.sPre.slot), s, fr, pPos, pMax, fun loaded => ?_⟩,
    fun b' old' hOld' => ?_⟩
  · rw [pre, ← same, show b.tx.dataPtr 0 = AccountView.dataPtr (b.tx.slotPtr 0) from rfl] at loaded ⊢
    rw [ite_eq_right fun hc => absurd (by
      simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hc
      exact hc) loaded] at run
    svm_peel_all run
    obtain ⟨q, _, computed, run⟩ := (bind_ok_iff ..).mp run
    svm_peel_step run
    obtain ⟨_, qValue, _, _⟩ := MathAuto.mulDiv64_lift (hSpClk ▸ (by decide : 8 ≤ (STACK_MEM_HI - 40).toNat)) computed
    exact qValue ▸ UInt64.le_iff_toNat_le.mp (‹_› : (_ ≤ q))
  · cases hOld.symm.trans hOld'
    exact ⟨own, size, magic, wrt, hv, writes⟩
/-- Op 4 accepts updates only from the market's stored oracle signer. -/
theorem handleUpdateOracle_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    type_of% ((oracle_effect bounds run).1) := (oracle_effect bounds run).1
def closeProgram (b : TxSlotBundle c metas sg ix p n) (i j : Fin n) (size : UInt64) : SolanaM Unit := do
  zeroWordsRun (b.dataPtr i.val) (size >>> 3)
  PortfolioHeader.set_magic (b.dataPtr i.val) MAGIC_CLOSED
  let funds ← AccountView.lamports (b.slotPtr i.val)
  let destFunds ← AccountView.lamports (b.slotPtr j.val)
  AccountView.setLamports (b.slotPtr j.val) (← checkedAdd64 destFunds funds)
  AccountView.setLamports (b.slotPtr i.val) 0
theorem closeTail {c metas sg ix p k} (b : TxSlotBundle c metas sg ix p k) {i j : Fin k}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) (hne : i ≠ j) (wi : metaIsWritable metas (b.key i) = true)
    (wj : metaIsWritable metas (b.key j) = true) {size : UInt64}
    (sz : b.sPre.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = size)
    (hsize : size.toNat ≤ (b.acct i).data.size) (fit : (0 : UInt64).toNat + 4 ≤ size.toNat) {t : SvmState}
    {destKey : Pubkey} (hkj : b.key j = destKey) (run : closeProgram b i j size b.sPre = .ok () t) :
    (∃ src dst, (commitTx c metas sg t).accts (b.key i) = some src ∧
      (commitTx c metas sg t).accts destKey = some dst ∧ src.lamports = 0 ∧
      dst.lamports.toNat = (c.acctOrEmpty (b.key i)).lamports.toNat + (c.acctOrEmpty destKey).lamports.toNat) ∧
    ∃ mid, MemStackOr b.sPre mid (b.inDirtyDataSlots [i.val]) ∧
      MemStackOr mid t (fun x => inSpan (b.slotPtr j.val + ABI.accLamportsOffset) 8 x ∨
        inSpan (b.slotPtr i.val + ABI.accLamportsOffset) 8 x) ∧ mid.readU32 (b.dataPtr i.val) = MAGIC_CLOSED := by
  have hv := b.slot_dataSpanValid_of_eq ni sz
  have hSpan {n : Fin k} (nd : b.nonDup n = true) : SpanValid (b.slotPtr n.val) 88 := FrameAuto.slot_spanValid
    (FrameAuto.slot_base_span (by simp [FrameAuto.slotSize, ABI.maxPermittedDataIncrease])) nd
  obtain ⟨⟨⟩, s0, hzero, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s1, hmagic, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨magic, w1⟩ := storeU32_at_spec hv fit (hmagic : storeU32 (b.dataPtr i.val) 0 MAGIC_CLOSED s0 = .ok () s1)
  have hDiv : (0 : UInt64).toNat + (size >>> 3).toNat * 8 ≤ size.toNat := by
    rw [UInt64.toNat_zero, Nat.zero_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_le_self _ 8
  have frame := ((zeroWords_memStackOr_span hv hDiv hzero).trans_same (fieldWithin hv fit w1)).weaken
    fun _ hx => slotDirty b ni (List.mem_singleton_self _) hsize hx
  have readLam {n : Fin k} (nd : b.nonDup n = true) : s1.readU64 (b.slotPtr n.val + ABI.accLamportsOffset) =
      (b.acct n).lamports := ((b.hdr_unchanged_of_inDirtyDataSlots frame nd).readU64 (hSpan nd)
    (by decide)).symm.trans (b.slot_info nd).2.2.2.2.2.1
  have lamSpan {n : Fin k} (nd : b.nonDup n = true) {v : UInt64} {a c : SvmState} (eq : c = a.writeU64
      (b.slotPtr n.val + ABI.accLamportsOffset) v) : MemStackOr a c (inSpan (b.slotPtr n.val + ABI.accLamportsOffset)
      8) := fun x hx => eq ▸ mem_writeU64_outside_span a _ x v ((hSpan nd).field_noWrap (by decide)).2.1
    fun hi => hx (Or.inr hi)
  svm_symexec run
  refine ⟨?_, s1, frame, (lamSpan nj hs1₁).trans_union (lamSpan ni hs1₂), by simpa only [u64_add_0] using magic⟩
  subst hkj
  refine ⟨_, _, commitTx_writable_at_slot c metas sg t wi (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i ni),
    commitTx_writable_at_slot c metas sg t wj (Nat.lt_of_lt_of_le j.isLt b.hLen) rfl (b.hNonDup j nj), hs1₂ ▸
      SvmState.readU64_writeU64_same _ _ _, by
        change (t.readU64 (b.slotPtr j.val + ABI.accLamportsOffset)).toNat = _
        rw [hs1₂, readU64_writeU64_disjoint_span s1₁ _ _ 0 ((hSpan ni).field_noWrap (by decide)).2.1
          ((hSpan nj).field_noWrap (by decide)).2.1 (by svm_disj), hs1₁, SvmState.readU64_writeU64_same,
          MathAuto.toNat_add_eq ‹_›, readLam ni, readLam nj, Nat.add_comm]
        rfl⟩
/-- Op 19 requires a signing authority and a distinct writable destination. -/
theorem closeAccount_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧ (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧ (Market.readBytes old.data).status = STATUS_RESOLVED)) ∧
      metaIsWritable metas b.accKey = true ∧ metaIsWritable metas (b.tx.key b.destCanon) = true ∧
      (b.tx.acct 0).owner = p ∧ ∃ size, (size = PflOff.size ∨ size = Market.size) ∧
        b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = size ∧ size.toNat ≤ (b.tx.acct 0).data.size ∧
        closeProgram b.tx 0 b.destCanon size b.tx.sPre = .ok () t := by
  obtain ⟨⟨_, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl⟩ := Percolator.Core.SimpleOps.CloseAccountAccs.unpack_sound bounds unpack
  dsimp only at run
  have ⟨ni, na, nj⟩ := (⟨b.acc_nonDup, b.authority_nonDup, b.dest_canon_nonDup⟩ : _ ∧ _ ∧ _)
  iterate 3 svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨hNe, rfl⟩, run⟩ := via run (requireKeyNe_ok_iff _ _ _ _ _).mp
  obtain ⟨ownerKey, run⟩ := bind_requireKeyEq_ok run
  svm_peel_all run
  have distinct : b.accKey ≠ b.destKey := fun h => hNe ((b.tx.lift_read_keyPtr ni).trans
    (h.trans (b.dest_canon_key.symm.trans (b.tx.lift_read_keyPtr nj).symm)))
  have hle : (b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset)).toNat ≤
      (b.tx.acct ⟨0, by decide⟩).data.size := (b.tx.slot_info ni).2.2.2.2.2.2.1 ▸ Nat.mod_le _ _
  have info := ConstructiveChainAuto.slotFacts b.tx (k := 0) (by decide) ni
  refine ⟨b, (b.tx.slot_info na).2.2.2.2.2.2.2.1.mp ‹_›, distinct, ?_⟩
  split at run
  · rename_i isPfl
    svm_peel_step run
    have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = PflOff.size := ‹_›
    obtain ⟨⟨⟩, _, ⟨owner, rfl⟩, run⟩ := via run (PortfolioHeader.require_owner_ok_iff _ _ _ _ _).mp
    svm_peel_all run
    obtain ⟨⟨⟩, _, fl, run⟩ := (bind_ok_iff ..).mp run
    rw [(Percolator.Core.Kernels.Specs.checkAllLegsFlatLoop_spec _ 0 _ _ fl).1] at run
    have rPfl := PortfolioHeader.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
    refine ⟨Or.inl ⟨(congrArg PortfolioHeader.magic rPfl).trans (beq_iff_eq.mp isPfl),
      (congrArg PortfolioHeader.owner rPfl).trans (owner.trans (b.tx.lift_read_keyPtr (i := ⟨1, by decide⟩) na))⟩,
      info.writable.mp ‹_›, (b.tx.slot_info nj).2.2.2.2.2.2.2.2.1.mp ‹_›,
      info.owner.symm.trans (ownerKey.trans b.tx.lift_progId), _, .inl rfl, sz, sz ▸ hle, bind_pure_ok run⟩
  · split at run
    · rename_i isMkt
      obtain ⟨szEq, run⟩ := Verify.bind_require_ok run
      have sz : b.tx.sPre.readU64 (b.tx.slotPtr 0 + ABI.accDataLenOffset) = Market.size := beq_iff_eq.mp szEq
      obtain ⟨stRes, run⟩ := Verify.bind_require_ok run
      svm_peel_all run
      obtain ⟨rfl, _⟩ := (pure_ok_iff ..).mp (‹_› : (Pure.pure (Market.size >>> 3) : SolanaM UInt64) b.tx.sPre = _)
      have rMkt := Market.readBytes_eq_read_pre b.tx ni (Nat.le_trans (by decide) (sz ▸ hle))
      exact ⟨Or.inr ⟨(congrArg Market.magic rMkt).trans (beq_iff_eq.mp isMkt),
        (congrArg Market.status rMkt).trans (beq_iff_eq.mp stRes)⟩,
        info.writable.mp ‹_›, (b.tx.slot_info nj).2.2.2.2.2.2.2.2.1.mp ‹_›,
        info.owner.symm.trans (ownerKey.trans b.tx.lift_progId), _, .inr rfl, sz, sz ▸ hle, run⟩
    · cases run
theorem handleCloseAccount_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCloseAccount ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Percolator.Core.SimpleOps.CloseAccountAccs.Bundle c metas signers ix p,
      b.authorityKey ∈ signers ∧ b.accKey ≠ b.destKey ∧
      (∃ src dst, (commitTx c metas signers t).accts b.accKey = some src ∧
        (commitTx c metas signers t).accts b.destKey = some dst ∧ src.lamports = 0 ∧
        dst.lamports.toNat = (c.acctOrEmpty b.accKey).lamports.toNat + (c.acctOrEmpty b.destKey).lamports.toNat) ∧
      (let old := c.acctOrEmpty b.accKey
       ((PortfolioHeader.readBytes old.data).magic = MAGIC_PORTFOLIO ∧
        (PortfolioHeader.readBytes old.data).owner = b.authorityKey) ∨
       ((Market.readBytes old.data).magic = MAGIC_MARKET ∧ (Market.readBytes old.data).status = STATUS_RESOLVED)) := by
  obtain ⟨b, sig, ne, guards, wi, wj, _, sz, kind, len, fits, tail⟩ := closeAccount_effect bounds run
  have distinct : (0 : Fin 3) ≠ b.destCanon := fun eq => ne ((congrArg b.tx.key eq).trans b.dest_canon_key)
  exact ⟨b, sig, ne, (closeTail b.tx b.acc_nonDup b.dest_canon_nonDup distinct wi wj len fits
    (kind.elim (· ▸ by decide) (· ▸ by decide)) b.dest_canon_key tail).1, guards⟩
theorem genesisRecord {base mint vault : Ptr} {bump decimals freeze : UInt8}
    {s t : SvmState} (hv : SpanValid base Dex.size) (hm : SpanValid mint 32) (hvault : SpanValid vault 32)
    (dm : spansDisjoint base Dex.size mint 32) (dv : spansDisjoint base Dex.size vault 32) (run : (do
      zeroWordsRun base (Dex.size >>> 3)
      Dex.set_magic base MAGIC_DEX
      Dex.set_vaultBump base bump
      Dex.set_decimals base decimals
      Dex.set_allowFreeze base freeze
      Dex.copy_quoteMint base mint
      Dex.copy_vaultPda base vault
      Dex.set_nextMarketId base 1) s = .ok () t) : Dex.read t base = { zeroDex with
      magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze
      quoteMint := readPubkey s mint, vaultPda := readPubkey s vault, nextMarketId := 1 } ∧
      MemStackOr s t (inSpan base Dex.size) := by
  obtain ⟨⟨⟩, s0, zero, run⟩ := (bind_ok_iff ..).mp run
  have hz := Dex.zeroInit base hv (by simpa [zeroWordsRun] using zero)
  svm_symexec run 4
  have f4 : MemStackOr s s0₄ (inSpan base Dex.size) :=
    MemStackOr.trans_same (fun _ hx => hz.2.1 _ (fun hi => hx (Or.inr hi))) (by svm_frame_close)
  have u4 : Dex.read s0₄ base = { Dex.read s0 base with
      magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze } := by svm_struct_update
  obtain ⟨⟨⟩, s5, cMint, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rm, wm⟩ := Dex.read_after_copy_quoteMint _ _ _ _ hv (spansDisjoint_sub_left hv (by decide) dm)
    (Nat.le_of_lt hm.2) cMint
  have f5 := f4.trans_same (fieldWithin hv (by decide) wm)
  obtain ⟨⟨⟩, s6, cVault, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rv, wv⟩ := Dex.read_after_copy_vaultPda _ _ _ _ hv (spansDisjoint_sub_left hv (by decide) dv)
    (Nat.le_of_lt hvault.2) cVault
  rw [Dex.set_nextMarketId_read _ _ hv run, rv, readPubkey_eq_of_memStackOr_span hvault (spansDisjoint_symm dv) f5,
    rm, readPubkey_eq_of_memStackOr_span hm (spansDisjoint_symm dm) f4, u4, hz.1]
  exact ⟨rfl, (f5.trans_same (fieldWithin hv (by decide) wv)).trans_same (Dex.set_nextMarketId_memStackOr_struct
    _ _ _ _ hv run)⟩
section InitVault
private theorem initVaultCpis (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ (p ≠ splToken2022ProgId ∧ Token2022NoOwnerEscalation p hCpi))
    {top s2 s3 s4 : SvmState} {bump : UInt8} {rent cur : UInt64}
    (tokId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splTokenProgId ∨
      accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splToken2022ProgId)
    (sysId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId)
    (topup : (if cur < rent then CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3)
      (rent - cur) else pure ()) (b.tx.sPreCpi hCpi) = .ok () top)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump top = .ok () s2)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump s2 = .ok () s3)
    (hInit : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) s3 = .ok () s4) :
    (b.tx.acct 3).data.size = 0 ∧ s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
      MemStackOr b.tx.sPre s4 (fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∧ AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88 ∧
      readPubkey s4 (AccountView.keyPtr b.mintPtr) = b.tx.key 2 ∧
      readPubkey s4 (AccountView.keyPtr b.vaultPdaPtr) = b.tx.key 3 := by
  have nd := b.allNonDup
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) : WithinSlot b.tx i (b.tx.slotPtr i.val + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, pad])
  have ⟨i0, i1, i2, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨b.tx.slot_info (nd ⟨0, by decide⟩), b.tx.slot_info (nd ⟨1, by decide⟩), b.tx.slot_info (nd ⟨2, by decide⟩),
    b.tx.slot_info (nd ⟨3, by decide⟩), b.tx.slot_info (nd ⟨4, by decide⟩), b.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i1 i2 i3 i4 i5
  have ⟨k0, k3, k4, own3, data3⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega), keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega),
    keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega), ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega),
    dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)⟩
  obtain ⟨topFr, hH1, hLow, hHigh⟩ : MemStackOr b.tx.sPre top (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      top.cpiHandler = hCpi ∧ 1024 ≤ top.stackSp.toNat ∧ top.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    split at topup
    · have hKey13 : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 1) ≠ accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 3) := by
        rw [TxSlotBundle.sPreCpi, serializeTxWithCpi_accKey, serializeTxWithCpi_accKey]
        intro he
        exact b.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩)
          (nd ⟨1, by decide⟩) (nd ⟨3, by decide⟩) (i1.2.2.2.1.symm.trans (he.trans i3.2.2.2.1))
      obtain ⟨sp, h, _, _, _, _, _, _, _, _, _, mem⟩ := systemTransfer_ok hPol rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by omega) sysId i1.1 (by omega) i3.1 (by omega)
        (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3)) hKey13 topup
      have hTop : top.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      exact ⟨mem, h, hTop ▸ by decide, hTop ▸ by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      exact ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  let W (x : Ptr) := inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x
  have toW {a c : SvmState} {Q : Ptr → Prop} (fr : MemStackOr a c Q)
      (sub : ∀ x, Q x → inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) : MemStackOr a c W :=
    fr.weaken fun _ hx => Or.inr (sub _ hx)
  have ⟨n8, n72, n213⟩ : (8 : UInt64).toNat = 8 ∧ ABI.accLamportsOffset.toNat = 72 ∧
    (213 : UInt64).toNat = 213 := ⟨rfl, rfl, rfl⟩
  have lam3 : (b.tx.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.tx.slotPtr 3).toNat + 72 :=
    u64_add_toNat_noWrap (by omega)
  have W1 : MemStackOr b.tx.sPre top W := topFr.weaken fun _ => Or.imp_right fun hx => by
    unfold inSpan at hx ⊢
    omega
  have tokKey : b.tx.key 4 = splTokenProgId ∨ b.tx.key 4 = splToken2022ProgId :=
    tokId.imp (fun h => (b.tx.lift_read_keyPtr (nd 4)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans h))
      (fun h => (b.tx.lift_read_keyPtr (nd 4)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans h))
  have sysKey : b.tx.key 5 = systemProgId :=
    (b.tx.lift_read_keyPtr (nd 5)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans sysId)
  have hVault : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, pad])
  have hdr {s} (fr : MemStackOr b.tx.sPre s W) (i : Fin 6) (h : i.val ∉ [1, 3]) :
      AccMemUnchanged b.tx.sPre s (b.tx.slotPtr i.val) 88 := by
    have head := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, pad])
    exact fr.accMemUnchanged (FrameAuto.slot_spanValid head (nd i))
      (Avoids.or (Avoids.span (slots_disjoint head (fits 1) (fun eq => h (eq ▸ by decide)) (nd i) (nd 1)))
        (Avoids.span (slots_disjoint head hVault (fun eq => h (eq ▸ by decide)) (nd i) (nd 3))))
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  have ⟨n80, n165, n200, n224⟩ : (80 : UInt64).toNat = 80 ∧ (165 : UInt64).toNat = 165 ∧
      (200 : UInt64).toNat = 200 ∧ (224 : UInt64).toNat = 224 :=
    ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨sp2, _, h2, _, _, preLen, _, _, s2Len, _, _, allocFr⟩ := systemAllocateSigned_memStackOr hPol hH1
    (by omega) hHigh i5.1 (by omega) (keyAt W1 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have h80 : (b.tx.slotPtr 3 + 80).toNat = (b.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have h88 : (b.tx.slotPtr 3 + 88).toNat = (b.tx.slotPtr 3).toNat + 88 := data3
  have W2 : MemStackOr b.tx.sPre s2 W := W1.trans_same (toW allocFr fun _ hx => by
    change inSpanNat (b.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (b.tx.slotPtr 3 + 88) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, h88] at hx ⊢
    rcases hx with h | h
    · omega
    · omega)
  have sp2' : s2.stackSp.toNat = top.stackSp.toNat - 200 := by rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, s3Own, _, assignFr⟩ := systemAssignSigned_memStackOr hPol (h2.trans hH1)
    (by omega) (by omega) i5.1 (by omega) (keyAt W2 5 (by decide) |>.trans sysKey) i3.1 (by omega)
    (by omega) (by omega) (by omega) (by omega) hAssign
  have W3 : MemStackOr b.tx.sPre s3 W := W2.trans_same (toW assignFr fun _ hx => by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega)
  have sp3' : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  obtain ⟨lenLe, W4⟩ := tokenInitializeAccount3_initVault_step b.tx nd hPol hGuard (h3.trans (h2.trans hH1))
    (by omega) (by omega) tokKey W3 (keyAt W3) (keyAt W2) s2Len s3Own assignFr hInit
  have d31 := slots_disjoint (slot_subspan (off := ABI.accKeyOffset) (w := 32) (nd 3)
    (by simp [slotSize, ABI.accKeyOffset, pad])) (fits 1) (by decide) (nd 3) (nd 1)
  have vaultKey : readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr 3)) = b.tx.key 3 := by
    refine (W4.readPubkey_disjoint (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fun x hKey h => ?_).trans
      (b.tx.lift_read_keyPtr (i := 3) (nd 3))
    refine h.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm d31) hKey) fun hv => ?_
    change inSpan (AccountView.keyPtr (b.tx.slotPtr 3)) 32 x at hKey
    simp only [inSpan, k3, own3, UInt64.reduceToNat] at hKey hv
    omega
  have length : top.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      b.tx.sPre.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) := by
    have lenSpan := slot_subspan (b := b.tx) (i := 3) (off := ABI.accDataLenOffset) (w := 8) (nd 3)
      (by simp [slotSize, ABI.accDataLenOffset, pad])
    have head := slot_spanValid (slot_base_span (i := 3) (b := b.tx) (w := 88) (by simp [slotSize, pad])) (nd 3)
    exact topFr.readU64_disjoint (FrameAuto.slot_spanValid lenSpan (nd 3))
      (Avoids.or (Avoids.span (slots_disjoint lenSpan (fits 1) (by decide) (nd 3) (nd 1)))
        (Avoids.span (fields_disjoint head (by decide) (by decide) (by decide))))
  have empty := congrArg UInt64.toNat (preLen.symm.trans (length.trans i3.2.2.2.2.2.2.1))
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at empty
  exact ⟨empty.symm, lenLe, W4, hdr W4 0 (by decide), keyAt W4 2 (by decide), vaultKey⟩

/-- General initialization effect theorem supporting legacy SPL Token, `defaultCpiHandler`,
    and Token-2022 (`splToken2022ProgId`) under `Token2022NoOwnerEscalation`.
    Verifies mint policy acceptance, vault CPI isolation (`dataLen ≤ 165`), and
    genesis `Dex` record construction. -/
theorem initDex_effect {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ (p ≠ splToken2022ProgId ∧ Token2022NoOwnerEscalation p hCpi))
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (run : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 → ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
        CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent (b.tx.sPreCpi hCpi) = .ok () sTop) ∧
      (∃ bump decimals freeze, Dex.read t b.dexData = { zeroDex with
        magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
        quoteMint := readPubkey b.tx.sPre (AccountView.keyPtr b.mintPtr)
        vaultPda := readPubkey b.tx.sPre (AccountView.keyPtr b.vaultPdaPtr) }) ∧
      ∃ old s4, c.accts b.dexKey = some old ∧ old.data.size = Dex.size.toNat ∧ byteArrayReadU32 old.data 0 = 0 ∧
        metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.vaultPdaKey = true ∧
        (b.tx.acct 3).data.size = 0 ∧ s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
        MemStackOr b.tx.sPre s4 (fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
          inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∧
        AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88 ∧ MemStackOr s4 t (inSpan b.dexData Dex.size) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds (unpackAt unpack)
  have nd := b.allNonDup
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨signed, run⟩ := bind_checkSigner_ok run
  obtain ⟨writable, run⟩ := bind_checkWritable_ok run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨⟨⟩, _, ⟨rfl, dexWrt, old, hOld, _, size, magic, hv⟩, run⟩ := via run (freshChecked b.tx (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨hTokId, rfl⟩, run⟩ := via run (TypedVaultSpecs.kernel_checkToken_iff ..).mp
  obtain ⟨⟨⟩, _, ⟨hSysId, rfl⟩, run⟩ := via run (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp
  svm_peel_body run
  have rentMin := of_decide_eq_true (Bool.and_eq_true_iff.mp hreq).2
  obtain ⟨⟨⟩, sf, hMint, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, _⟩ := Token2022Specs.requireCollateralMint_sound hMint
  obtain ⟨beforeLamports, _, lam, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨lamEq, rfl⟩ := (rawLoadU64_ok_iff (b.tx.slotPtr 3 + ABI.accLamportsOffset) _ _ _).mp lam
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨vsz, len, mem, header, mint, vault⟩ :=
    initVaultCpis b policy hGuard hTokId hSysId topup hAlloc hAssign hInit3
  have fit := acctFit b.tx hOld size
  obtain ⟨readback, tail⟩ := genesisRecord hv (b.tx.keyPtr_spanValid (nd 2)) (b.tx.keyPtr_spanValid (nd 3))
    (dataKeyDisj b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit)
    (dataKeyDisj b.tx (by decide : (3 : Fin 6) ≠ 0) (nd 0) (nd 3) fit) run
  change readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr (2 : Fin 6).val)) = _ at mint
  change readPubkey sGen (AccountView.keyPtr (b.tx.slotPtr (3 : Fin 6).val)) = _ at vault
  rw [mint.trans (b.tx.lift_read_keyPtr (i := 2) (nd 2)).symm,
    vault.trans (b.tx.lift_read_keyPtr (i := 3) (nd 3)).symm] at readback
  refine ⟨b, (ConstructiveChainAuto.slotFacts b.tx (k := 1) (by decide) (nd 1)).signer.mp signed,
    fun hz => ⟨_, sTop, rentMin, ?_⟩, ⟨_, _, _, readback⟩, old, sGen, hOld, size, magic, dexWrt,
    (ConstructiveChainAuto.slotFacts b.tx (k := 3) (by decide) (nd 3)).writable.mp writable,
    vsz, len, mem, header, tail⟩
  rw [lamEq.trans ((b.tx.slot_info (nd 3)).2.2.2.2.2.1.trans hz)] at topup
  change CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3) _ (b.tx.sPreCpi hCpi) = .ok () sTop
  simpa only [UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 2_039_280) rentMin, ↓reduceIte, UInt64.sub_zero]
    using topup

end InitVault

/-- A successful initialization installs the full genesis record after the vault CPIs. -/
theorem handleInitDex_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 → ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
          CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent b.tx.sPre = .ok () sTop) ∧
      ∃ (start : {s : SvmState // s = b.tx.sPre}) (bump decimals freeze : UInt8), Dex.read t b.dexData = { zeroDex with
          magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
          quoteMint := readPubkey start.val (AccountView.keyPtr b.mintPtr)
          vaultPda := readPubkey start.val (AccountView.keyPtr b.vaultPdaPtr) } ∧ Conserved (Dex.read t b.dexData) := by
  obtain ⟨b, sig, rent, ⟨bump, dec, freeze, record⟩, _⟩ := initDex_effect bounds
    (defaultCpiHandler_satisfies_cpiPolicyAgave p) (Or.inl rfl) (fun {_} h => h) run
  exact ⟨b, sig, rent, ⟨b.tx.sPre, rfl⟩, bump, dec, freeze, record,
    (congrArg Conserved record).mpr (rfl : (0 : Nat) = 0)⟩
private def mktFields (m : Market) := (m.magic, m.status, m.adlLong, m.kLong)
private theorem mktOptCopy {mData off src : Ptr} {c : Prop} [Decidable c] {s₀ s t : SvmState}
    (vm : SpanValid mData Market.size) (fit : off.toNat + 32 ≤ Market.size.toNat)
    (hb : off = Market.rewardRecipientOff ∨ off = Market.insuranceAuthOff ∨ off = Market.bufferAuthOff)
    (prev : MemStackOr s₀ s (inSpan mData Market.size) ∧ mktFields (Market.read s mData) = (MAGIC_MARKET,
      STATUS_ACTIVE, ADL_ONE, K_ZERO)) (h : (if c then pubkeyCopy (mData + off) src else pure ()) s = .ok () t) :
    MemStackOr s₀ t (inSpan mData Market.size) ∧ mktFields (Market.read t mData) =
      (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
  split at h
  · have fr := (PeelFrameAuto.pubkeyCopy_memStackOr (vm.field_noWrap fit).2.1 h).weaken fun _ => vm.inSpan_sub fit
    refine ⟨prev.1.trans_same fr, Eq.trans ?_ prev.2⟩
    rcases hb with rfl | rfl | rfl
    all_goals svm_pres_close
  · exact ((pure_ok_iff ..).mp h).2 ▸ prev
open TypedChainComposition in
theorem createMarket_effect {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ d m,
      c.accts b.dexKey = some d ∧ c.accts b.mktKey = some m ∧ IsDexAcct p d ∧
      m.data.size = Market.size.toNat ∧ byteArrayReadU32 m.data 0 = 0 ∧
      metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.mktKey = true ∧
      MemStackOr b.tx.sPre t (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) ∧
      Dex.read t b.dexData = {dexOf d with nextMarketId := (dexOf d).nextMarketId + 1} ∧
      (Dex.read t b.dexData).nextMarketId.toNat = (dexOf d).nextMarketId.toNat + 1 ∧ SpanValid b.mktData Market.size ∧
      mktFields (Market.read t b.mktData) = (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
  obtain ⟨⟨_, _, _, _, _, _⟩, _, unpack, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.CreateMarketAccs.unpack_sound bounds unpack
  dsimp only at run
  svm_peel_step run
  obtain ⟨⟨⟩, _, ⟨wd, rfl⟩, run⟩ := via run (b.tx.lift_checkWritable (b.allNonDup 0))
  have nd := b.allNonDup
  obtain ⟨⟨⟩, _, ⟨rfl, oldD, hD, owner, szD, magic, vd⟩, run⟩ := via run (b.tx.lift_checkOwnedMagic (nd 0) (by decide))
  obtain ⟨⟨⟩, _, checkM, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, wm, aM, hM, _, szM, uninit, vm⟩ :=
    freshChecked (hCpi := defaultCpiHandler) b.tx (nd 1) (by decide) checkM
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := via run (Dex.require_quoteMint_ok_iff _ _ _ _ _).mp
  obtain ⟨fCfg, run⟩ := do_if_same (PureM.loadU64 _ _) run
  obtain ⟨frontBps, run⟩ := do_if_same (PureM.loadU16 _ _) run
  svm_peel_all run
  replace run := peelFeeGuard run
  svm_peel_all run
  obtain ⟨_, mid, mul, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, run⟩ := Verify.bind_require_ok run
  obtain ⟨_, sId, ⟨rfl, hMid⟩, run⟩ := via run (Dex.get_nextMarketId_ok_iff _ _ _ _).mp
  rw [hMid] at run
  obtain ⟨⟨_, inc⟩, run⟩ := Verify.bind_checkedAdd64_ok run
  obtain ⟨⟨⟩, u, setId, run⟩ := (bind_ok_iff ..).mp run
  have hMul := Core.Kernels.Specs.mulDiv64Ceil_step ⟨(by decide : 8 ≤ STACK_MEM_HI.toNat), Nat.le_refl _⟩ mul
  have dFit := acctFit b.tx hD szD
  have readStable : Dex.read mid b.dexData = Dex.readBytes oldD.data := (Dex.read_eq_of_memStackOr vd
    hMul.2.2.2.1 (fun _ _ h => h.elim)).trans (accountEq b.tx (i := ⟨0, by decide⟩) hD ▸
      Dex.readBytes_eq_read_pre b.tx (nd 0) dFit).symm
  rw [show (Dex.read mid (AccountView.dataPtr (b.tx.slotPtr 0))).nextMarketId = (Dex.read mid b.dexData).nextMarketId
    from rfl, show UInt64.toNat 1 = 1 from rfl, readStable] at inc
  have updated : Dex.read u b.dexData = {Dex.readBytes oldD.data with nextMarketId :=
      (Dex.readBytes oldD.data).nextMarketId + 1} := (Dex.set_nextMarketId_read _ _ vd setId).trans
    (congrArg (fun d => {d with nextMarketId := d.nextMarketId + 1}) readStable)
  have hSp := Dex.set_nextMarketId_stackSp _ _ _ _ setId
  have hSpLo : 41 ≤ u.stackSp.toNat := hSp ▸ Nat.le_trans (by decide : 41 ≤ STACK_MEM_HI.toNat - 8) hMul.2.2.1.1
  have vm1 : SpanValid (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size := vm
  obtain ⟨⟨⟩, s0, ⟨w0, hSp0, _⟩, run⟩ := via run (zeroInit_all_zero_fields _ _ vm1 (by decide))
  svm_symexec run 7
  have hSp7 : s0₇.stackSp = u.stackSp := (by svm_frame_close : s0₇.stackSp = s0.stackSp).trans hSp0
  obtain ⟨clk, sC, ⟨_, fClk, hSpClk⟩, run⟩ := via run (clock (hSp7.symm ▸ hSpLo) (hSp7.symm ▸ (hSp ▸ hMul.2.2.1.2)))
  svm_symexec run 13
  have fCHi : MemStackOr sC sC₁₃ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1) + 88) 216) := by svm_frame_close
  have p13 : mktFields (Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1))) =
      (MAGIC_MARKET, STATUS_ACTIVE, ADL_ONE, K_ZERO) := by
    have hMag : (Market.read s0₆ (AccountView.dataPtr (b.tx.slotPtr 1))).magic = MAGIC_MARKET := by
      svm_struct_update
    have hSt : (Market.read s0₆ (AccountView.dataPtr (b.tx.slotPtr 1))).status = STATUS_ACTIVE := by
      svm_struct_update
    have read13 :=
      (show Market.read sC₁₃ (AccountView.dataPtr (b.tx.slotPtr 1)) = _ from by svm_struct_update)
    simpa [mktFields, hMag, hSt] using congrArg mktFields read13
  have early : MemStackOr s0 s0₇ (inSpan (AccountView.dataPtr (b.tx.slotPtr 1)) Market.size) := by
    apply (‹SymFrame _ s0 s0₇›.to_memStackOr (hSp0 ▸ hSp ▸ hMul.2.2.1.2)).weaken
    repeat' apply AccountFrameAuto.WallOf.sub_or
    all_goals exact fun _ => wSpan_inSpan vm1 (by decide)
  have fH := ((fieldWithin vm1 (by decide) w0).trans_same early).trans_same
    (fClk.stack_then (fCHi.weaken fun _ => vm1.inSpan_sub (by decide)))
  obtain ⟨u1, h1, run⟩ := KernelSpecs.do_if_jp_ok run
  have p1 := mktOptCopy vm1 (by decide) (Or.inl rfl) ⟨fH, p13⟩ h1
  obtain ⟨⟨⟩, u2, ⟨rf, wf⟩, run⟩ := via run (Market.read_after_set_fundingCfg _ _ _ _ vm1)
  obtain ⟨⟨⟩, uPrem, ⟨rp, wp⟩, run⟩ := via run (Market.read_after_set_premiumEwma _ _ _ _ vm1)
  have framed := (p1.1.trans_same (fieldWithin vm1 (by decide) wf)).trans_same (fieldWithin vm1 (by decide) wp)
  obtain ⟨u3, h3, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨marketFrame, initOk⟩ := mktOptCopy vm1 (by decide) (Or.inr (Or.inr rfl))
    (mktOptCopy vm1 (by decide) (Or.inr
    (Or.inl rfl)) ⟨framed, (congrArg mktFields rp).trans ((congrArg mktFields rf).trans p1.2)⟩ h3) run
  have stable := Dex.read_eq_of_memStackOr vd marketFrame fun _ hx hy => not_inSpan_of_spansDisjoint
    (b.tx.lift_disj_data (by decide : (0 : Fin 4) ≠ 1) (nd 0) (nd 1) dFit (acctFit b.tx hM szM)) hy hx
  have dex := stable.trans updated
  have frame := hMul.2.2.2.1.stack_then (Dex.set_nextMarketId_memStackOr_struct _ _ _ _ vd setId)
  exact ⟨b, oldD, aM, hD, hM, ⟨owner, szD, magic⟩, szM, uninit, wd, wm,
    frame.trans_union marketFrame, dex, dex ▸ inc, vm, initOk⟩
/-- Op 2 stages an overflow-checked DEX ID increment and initializes the market. -/
theorem handleCreateMarket_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.CreateMarketAccs.Bundle c metas signers ix p, ∃ old, c.accts b.dexKey = some old ∧
        let d := Dex.readBytes old.data
        (Dex.read t b.dexData) = {d with nextMarketId := d.nextMarketId + 1} ∧
        (Dex.read t b.dexData).nextMarketId.toNat = d.nextMarketId.toNat + 1 ∧
        (Conserved (Dex.read t b.dexData) ↔ Conserved d) ∧
        (Market.read t b.mktData).magic = MAGIC_MARKET ∧ (Market.read t b.mktData).status = STATUS_ACTIVE ∧
        (Market.read t b.mktData).adlLong = ADL_ONE ∧ (Market.read t b.mktData).kLong = K_ZERO := by
  obtain ⟨b, d, _, hd, _, _, _, _, _, _, _, dex, inc, _, initOk⟩ := createMarket_effect bounds run
  simp only [mktFields, Prod.mk.injEq] at initOk
  exact ⟨b, d, hd, dex, inc, dex ▸ Iff.rfl, initOk⟩

/-- `handleInitDex` rejects any extended mint (`dataLen ≠ 82`) carrying one of the 11
    accounting- or ABI-breaking Token-2022 extensions under both `allowFreeze = 0` and
    `allowFreeze = 1`. -/
theorem handleInitDex_rejects_accounting_extensions
    {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (hBadMint : ∀ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
      (b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) ≠ Token2022.BASE_MINT_SIZE ∧
      ∃ ty ∈ [Token2022.ExtensionType.TransferFeeConfig, Token2022.ExtensionType.TransferHook,
        Token2022.ExtensionType.Pausable, Token2022.ExtensionType.ScaledUiAmount,
        Token2022.ExtensionType.InterestBearingConfig, Token2022.ExtensionType.NonTransferable,
        Token2022.ExtensionType.ConfidentialTransferMint,
        Token2022.ExtensionType.ConfidentialTransferFeeConfig,
        Token2022.ExtensionType.ConfidentialMintBurn, Token2022.ExtensionType.MintCloseAuthority,
        Token2022.ExtensionType.PermissionedBurn],
      ∃ payload, Token2022Specs.ExtensionAt (b.tx.sPreCpi hCpi) (AccountView.dataPtr (b.tx.slotPtr 2)) ty
        ((b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 2 + ABI.accDataLenOffset) - Token2022.TLV_START_OFF)
        Token2022.TLV_START_OFF payload) :
    handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) ≠ .ok () t := by
  intro run
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds (unpackAt unpack)
  have nd := b.allNonDup
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := bind_checkSigner_ok run
  obtain ⟨_, run⟩ := bind_checkWritable_ok run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨⟨⟩, _, ⟨rfl, _⟩, run⟩ := via run (freshChecked b.tx (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := via run (TypedVaultSpecs.kernel_checkToken_iff ..).mp
  obtain ⟨⟨⟩, _, ⟨_, rfl⟩, run⟩ := via run (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp
  svm_peel_body run
  obtain ⟨⟨⟩, sf, hMint, _⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hLong, ty, hTy, payload, hExt⟩ := hBadMint b
  exact Token2022Specs.requireCollateralMint_rejects_accounting_extensions hLong hTy hExt hMint

/-- Single-entry KYC/metadata Token-2022 mint acceptance for `handleInitDex`: when
    `allowFreeze = 1`, `requireCollateralMint` accepts a Token-2022 mint carrying
    `DefaultAccountState`, `PermanentDelegate`, `MetadataPointer`, or `TokenMetadata`, and
    every succeeding `handleInitDex` transaction writes `quoteMint`, `vaultPda`, and a
    165-byte-bounded vault account under `Token2022NoOwnerEscalation`. -/
theorem handleInitDex_accepts_kyc_extension
    {c metas signers ix p hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {decimals : UInt8} {ty size : UInt16}
    (hOwner : accOwner (b.tx.sPreCpi hCpi) b.mintPtr = accKey (b.tx.sPreCpi hCpi) b.tokProgPtr)
    (hTok22 : accKey (b.tx.sPreCpi hCpi) b.tokProgPtr = splToken2022ProgId)
    (hLen : (b.tx.sPreCpi hCpi).readU64 (b.mintPtr + ABI.accDataLenOffset) =
      Token2022.TLV_START_OFF + 4 + size.toUInt64)
    (hNe355 : size ≠ 185)
    (hPtr : AccountView.dataPtr b.mintPtr ≤
      AccountView.dataPtr b.mintPtr + (b.tx.sPreCpi hCpi).readU64 (b.mintPtr + ABI.accDataLenOffset))
    (hAcctTy : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + Token2022.ACCOUNT_TYPE_OFF) =
      Token2022.ACCT_TYPE_MINT)
    (hInit : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + 45) = 1)
    (hDec : (b.tx.sPreCpi hCpi).readU8 (AccountView.dataPtr b.mintPtr + 44) = decimals)
    (hTy : ty ∈ [Token2022.ExtensionType.DefaultAccountState, Token2022.ExtensionType.PermanentDelegate,
      Token2022.ExtensionType.MetadataPointer, Token2022.ExtensionType.TokenMetadata])
    (hTag : (b.tx.sPreCpi hCpi).readU16 (AccountView.dataPtr b.mintPtr + Token2022.TLV_START_OFF) = ty)
    (hTlvLen : (b.tx.sPreCpi hCpi).readU16
      (AccountView.dataPtr b.mintPtr + (Token2022.TLV_START_OFF + 2)) = size) :
    Token2022.requireCollateralMint b.mintPtr b.tokProgPtr decimals ((1 : UInt8) == 1)
      Err.illegalOwner Err.invalidAccountData Err.uninitializedAccount PErr.invalidParams
      (b.tx.sPreCpi hCpi) = .ok () (b.tx.sPreCpi hCpi) ∧
    (∀ t, CpiPolicyAgave p hCpi → p ≠ splToken2022ProgId → Token2022NoOwnerEscalation p hCpi →
      (∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
        .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
        Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
          .ok v (serializeTx c metas signers ix p)) →
      handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t →
      ∃ b' : Lifecycle.InitDexAccs.Bundle c metas signers ix p,
        (∃ bump dec' freeze, Dex.read t b'.dexData = { zeroDex with
          magic := MAGIC_DEX, vaultBump := bump, decimals := dec', allowFreeze := freeze, nextMarketId := 1
          quoteMint := readPubkey b'.tx.sPre (AccountView.keyPtr b'.mintPtr)
          vaultPda := readPubkey b'.tx.sPre (AccountView.keyPtr b'.vaultPdaPtr) }) ∧
        ∃ s4 : SvmState, s4.readU64 (b'.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165) := by
  refine ⟨?_, fun t pol hNe22 h22 unpackAt run => ?_⟩
  · have hBool : ((1 : UInt8) == 1) = true := rfl
    rw [hBool]
    exact Token2022Specs.requireCollateralMint_accepts_kyc_extension
      hOwner hTok22 hLen hNe355 hPtr hAcctTy hInit hDec hTy hTag hTlvLen
  · obtain ⟨b', _, _, rec, _, s4, _, _, _, _, _, _, hLen165, _, _, _⟩ :=
      initDex_effect bounds pol (Or.inr ⟨hNe22, h22⟩) unpackAt run
    exact ⟨b', rec, s4, hLen165⟩

/-- The serialized test-92 mint: base mint, mint discriminator, and three KYC TLVs. -/
def test92KycMint : ByteArray :=
  ⟨Array.ofFn fun k : Fin 275 => Token2022Cpi.fixtureMintByte false k.val⟩

/-- Check the complete concrete payload, including frozen default and both authority pointers. -/
theorem test92KycMint_layout :
    test92KycMint.size = 275 ∧
    byteArrayRead test92KycMint 45 = 1 ∧
    byteArrayRead test92KycMint 165 = Token2022.ACCT_TYPE_MINT ∧
    byteArrayReadU16 test92KycMint 166 = Token2022.ExtensionType.DefaultAccountState ∧
    byteArrayReadU16 test92KycMint 168 = 1 ∧ byteArrayRead test92KycMint 170 = 2 ∧
    byteArrayReadU16 test92KycMint 171 = Token2022.ExtensionType.PermanentDelegate ∧
    byteArrayReadU16 test92KycMint 173 = 32 ∧
    byteArrayReadU16 test92KycMint 207 = Token2022.ExtensionType.MetadataPointer ∧
    byteArrayReadU16 test92KycMint 209 = 64 := by
  decide +kernel

/-- The three-extension image passes the actual collateral mint guard. -/
theorem test92KycMint_accepted :
    (match Token2022.requireCollateralMint ((Token2022Cpi.fixtureInfo 1).lamportsPtr - 72) (256 - 8)
      6 true 1 1 1 1 { mem := Token2022Cpi.fixtureMem true } with
      | .ok _ _ => true
      | .err _ _ => false) = true := by
  decide +kernel

/-- Real SolInstruction and SolAccountInfo descriptors for the frozen-default KYC fixture. -/
def test92InitMemory : UInt64 → UInt8 := fun p =>
  let x := p.toNat
  if 2048 ≤ x && x < 2088 then
    Token2022Cpi.wordByte ([256, 512, 2, 768, 33].getD ((x - 2048) / 8) 0) ((x - 2048) % 8)
  else if 1024 ≤ x && x < 1136 then
    let n := (x - 1024) / 56
    let k := (x - 1024) % 56
    let info := Token2022Cpi.fixtureInfo n
    if k < 40 then
      Token2022Cpi.wordByte
        ([info.keyPtr, info.lamportsPtr, info.dataLen, info.dataPtr, info.ownerPtr].getD (k / 8) 0) (k % 8)
    else if k = 49 && n = 0 then 1 else 0
  else (Token2022Cpi.fixtureMem true) p

def test92InitState : SvmState :=
  { mem := test92InitMemory, cpiHandler := token2022CpiHandler }

def test92InitInvocation : CpiInvocation :=
  decodeCpiInvocation test92InitState.mem 2048 1024 2 0 0
    test92InitState.callerProgramId test92InitState.txDataAllocated test92InitState.callerSlotPrivileges

def test92InitPre : Init22Pre test92InitState.mem test92InitInvocation where
  token2022 := ⟨rfl, rfl, rfl, rfl⟩
  opcode := by decide +kernel
  acc := Token2022Cpi.fixtureInfo 0
  mint := Token2022Cpi.fixtureInfo 1
  state := 2
  infos := rfl
  checks := by decide +kernel
  defaultState := by decide +kernel
  safe := by decide +kernel

/-- Construct the successful syscall on the concrete mint, without an assumed callee execution. -/
theorem test92_initializeAccount3_syscall_exists :
    ∃ t, sysInvokeSignedC 2048 1024 2 0 0 test92InitState = .ok 0 t := by
  apply TypedToken2022Guard.initializeAccount3_token2022_syscall_exists rfl test92InitPre
  intro propMem post
  obtain ⟨acc, mint, state, infos, _, _, defaultState, image, _⟩ := post
  rw [test92InitPre.infos] at infos
  simp only [List.cons.injEq, and_true] at infos
  obtain ⟨rfl, rfl⟩ := infos
  rw [test92InitPre.defaultState] at defaultState
  cases Option.some.inj defaultState
  subst propMem
  refine ⟨by decide, Or.inr (by decide), by decide, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro impossible
    cases impossible
  · intro impossible
    cases impossible
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Percolator.Verify.TypedSimpleSpecs
