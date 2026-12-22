import LeanSVM.Verify.Token2022Transfer
import Percolator.Verify.AbstractToken2022VaultCpiTypes
namespace Percolator.Verify.AbstractToken2022VaultCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open LeanSVM.Verify.ExitViewAuto (ExistingFunded)
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps Percolator.Verify.TypedToken2022Guard
open LeanSVM.Verify.Token2022Transfer
open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open Percolator.Core.Kernels hiding getClockSlot
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
/-- Post-state facts of a vault handler covering both SPL Token v1 and Token-2022 transfers. -/
structure PostGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop where
  tokProg : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId
  frameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots [src.val, dst.val] x) →
    post.mem x = b.sPre.mem x
  dexRead : Dex.read post (b.dataPtr 0) = dexUpdate (Dex.read b.sPre (b.dataPtr 0))
  stateRead : codec.read post (b.dataPtr 1) = stateUpdate (codec.read b.sPre (b.dataPtr 1))
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
      a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    a.owner = (b.acct 1).owner ∧ a.data.size = (b.acct 1).data.size ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  spl : b.key 6 = splTokenProgId → SplPostGen b src dst mint amount post
  tok22Keep : b.key 6 = splToken2022ProgId →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner ≠ splToken2022ProgId →
      (∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data) ∧
      (c.accts (b.key i) = none → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
        a'.owner = Pubkey.zero ∧ a'.data.size = 0)
  tok22KeepLam : b.key 6 = splToken2022ProgId →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner ≠ splToken2022ProgId →
      ∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data ∧ a.lamports.toNat ≤ a'.lamports.toNat
  tok22NoEsc : b.key 6 = splToken2022ProgId → Token2022RuntimeGuard pid hCpi →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner = splToken2022ProgId →
      ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' → a'.owner ≠ pid
  tok22OwnerEq : b.key 6 = splToken2022ProgId → Token2022RuntimeGuard pid hCpi →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner = splToken2022ProgId →
      ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' → a'.owner = splToken2022ProgId
  others : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  othersNone : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = none →
    ∀ a', (commitTx c metas signers post).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0
abbrev VaultResult {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop :=
  PostGen codec b src dst mint amount dexUpdate stateUpdate hCpi post ∧
    (b.key 6 = splTokenProgId → VaultPost codec b src dst amount dexUpdate stateUpdate post)
abbrev FrameSlots (b : Slots c metas signers ix pid) (src dst : Fin 7) (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots [src.val, dst.val] x) →
    t.mem x = s.mem x
private theorem withinSlot_not_dirtySlots2 {b : Slots c metas signers ix pid} (nd : ∀ k, b.nonDup k = true)
    {src dst i : Fin 7} {p w : UInt64} (within : FrameAuto.WithinSlot b i p w) (hs : i ≠ src) (hd : i ≠ dst)
    {x : Ptr} (hx : inSpan p w x) : ¬ b.inDirtySlots [src.val, dst.val] x := by
  rintro ⟨j, hj, ndj, hf⟩
  obtain ⟨_, _⟩ := within
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hf
  have : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have : FrameAuto.slotSize b i = (b.acct i).data.size + 88 + 10240 := by
    unfold FrameAuto.slotSize
    omega
  rcases TxCommitFrame.slotDisjoint (fun h => by
      subst h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.val_inj] at hj
      exact hj.elim hs hd)
    (nd i) ndj with hsep | hsep
  all_goals omega
theorem clean_of_dirtySlots2 {b : Slots c metas signers ix pid} (nd : ∀ k, b.nonDup k = true)
    {s t : SvmState} {src dst i : Fin 7} {p w : UInt64}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (within : FrameAuto.WithinSlot b i p w) (hs : i ≠ src) (hd : i ≠ dst) : AccMemUnchanged s t p w := fun x hx =>
  (hFr x (Nat.le_trans (b.slot_info (nd i)).1 (Nat.le_trans within.1 hx.1))
    (withinSlot_not_dirtySlots2 nd within hs hd hx)).symm
theorem core_readback_slots (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} {post : SvmState} (frame : FrameSlots b src dst b.sPre post)
    (hSrc : i ≠ src) (hDst : i ≠ dst) (hw : metaIsWritable metas (b.key i) = true) :
    (b.acct i).lamports ≠ 0 → TxCommitFrame.SlotReadback b post i := by
  intro live
  refine (TxCommitFrame.readback_of_header ⟨nd i, hw⟩ live fun x hx => ?_).1
  exact (frame x (Nat.le_trans (b.slot_info (nd i)).1 hx.1) (not_or.mpr
    ⟨AccountHeaderTactic.bundle_hdr_not_inDirtyDataSlots b (nd i) x hx,
      withinSlot_not_dirtySlots2 nd (slotPrefix (b := b) (i := i) (w := 88) (by decide)) hSrc hDst hx⟩)).symm
theorem other_slots (b : Slots c metas signers ix pid) (funded : ExistingFunded c metas)
    {src dst : Fin 7} {post : SvmState} (frame : FrameSlots b src dst b.sPre post)
    {k : Pubkey} (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :
    (∀ a, c.accts k = some a → (commitTx c metas signers post).accts k = some a) ∧
    (c.accts k = none → ∀ a, (commitTx c metas signers post).accts k = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0) := by
  have frameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, src.val, dst.val] x →
      post.mem x = b.sPre.mem x := fun x hlo hx => frame x hlo fun hor => hx <| hor.elim
    (fun h => let ⟨i, hi, hn, hm⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
      ⟨i, List.mem_append_left [src.val, dst.val] hi, hn, hm⟩)
    (fun ⟨i, hi, hn, hm⟩ => ⟨i, List.mem_append_right [0, 1] hi, hn, hm⟩)
  let D : Pubkey → Prop := fun p => p = b.key 0 ∨ p = b.key 1 ∨ p = b.key src ∨ p = b.key dst
  have memDirty (j : Nat) (hj : j < metas.length) (hm : j ∈ [0, 1, src.val, dst.val]) : D (metas[j]'hj).key := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals simp [D, TxSlotBundle.key, TxSlotBundle.accMeta]
  have notDirty : ¬ D k := by simp [D, h0, h1, hs, ht]
  have avoid := AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (dirty := D) (slots := [0, 1, src.val, dst.val])
    fun i => memDirty i.val (Nat.lt_of_lt_of_le i.isLt b.hLen)
  refine ⟨fun a ha => Eq.trans (commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix pid post
      [0, 1, src.val, dst.val] b.hB (fun x hlo h => frameSlots x hlo fun ⟨i, hi, hn, hx⟩ =>
        h _ (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hn) hi hx)
      (fun j hj _ hk hm => notDirty (hk ▸ memDirty j hj hm)) (fun m => by cases ha.symm.trans m) (funded k)) ha,
    fun absent a ha => commitTx_preserves_universal_acct_pred
      (fun p a => c.accts p = none → ¬ D p → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩) c metas signers ix pid defaultCpiHandler post _ b.hB
      (fun _ _ h e => nomatch h.symm.trans e) frameSlots
      (fun _ j hj hk nd _ ⟨x, hx, hw⟩ _ hc => (avoid j hj nd (hk ▸ hc) x (hk ▸ hx) hw).elim) k a ha absent notDirty⟩
def VaultSigner (hCpi : VerifyCpiHandler) (pid : Pubkey)
    (priv : UInt64 → Option (Bool × Bool)) (lens : UInt64 → Option UInt64) (s : SvmState) : Prop :=
  CpiPolicyAgave pid hCpi ∧ s.cpiHandler = hCpi ∧ s.callerProgramId = pubkeyToBytes pid ∧
    s.callerSlotPrivileges = priv ∧ s.callerSlotOrigDataLens = lens ∧ StackRoom s 449
theorem VaultSigner.sub {lens : UInt64 → Option UInt64} {s t : SvmState} (signer : VaultSigner hCpi pid priv lens s)
    {ptr off amount err value : UInt64}
    (run : subU64At ptr off amount err s = .ok value t) : VaultSigner hCpi pid priv lens t := by
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp run
  exact signer
/-- Non-Token-2022 accounts never lose lamports across a Token-2022 CPI (`CpiPolicyAgave.2.2`). -/
def ForeignLamLe {count : Nat} (b : TxSlotBundle c metas signers ix pid count) (t : SvmState) : Prop :=
  ∀ i : Fin count, (b.acct i).owner ≠ splToken2022ProgId →
    (b.acct i).lamports.toNat ≤ (t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)).toNat

theorem ForeignLamLe.le {count : Nat} {b : TxSlotBundle c metas signers ix pid count} {t post : SvmState}
    (funds : ForeignLamLe b t) (i : Fin count) (owner : (b.acct i).owner ≠ splToken2022ProgId)
    {n : Nat} {b' : TxSlotBundle c metas signers ix pid n} {dirty : List Nat}
    (tail : MemStackOr t post (b'.inDirtyDataSlots dirty)) {j : Fin n} (nd : b'.nonDup j = true)
    (idx : j.val = i.val := by rfl) :
    ∀ a, c.accts (b.key i) = some a →
      a.lamports.toNat ≤ (post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)).toNat := by
  intro a ha
  have kept : t.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) =
      post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) := by
    have h := (AccountHeaderTactic.AllHeadersPreserved.of_memStackOr_data tail j nd).lamports_eq
    rw [idx] at h
    exact h
  have eq : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
  rw [← kept, ← eq]
  exact funds i owner

theorem ForeignLamLe.live {count : Nat} {b : TxSlotBundle c metas signers ix pid count} {t post : SvmState}
    (funds : ForeignLamLe b t) (funded : ExistingFunded c metas)
    (i : Fin count) (owner : (b.acct i).owner ≠ splToken2022ProgId)
    {n : Nat} {b' : TxSlotBundle c metas signers ix pid n} {dirty : List Nat}
    (tail : MemStackOr t post (b'.inDirtyDataSlots dirty)) {j : Fin n} (nd : b'.nonDup j = true)
    (idx : j.val = i.val := by rfl) :
    metaIsWritable metas (b.key i) = true → ∀ a, c.accts (b.key i) = some a →
      post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 := by
  intro hw a ha hZero
  have hLe := funds.le i owner tail nd idx a ha
  rw [hZero] at hLe
  have hNz : a.lamports ≠ 0 := funded _ hw _ ha
  exact hNz (UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero hLe))

private theorem credit_word_local {s t : SvmState} {m : UInt64 → UInt8} {inv : CpiInvocation}
    {w : CpiAccountInfo}
    (post : ∀ x, t.mem x = if cpiAddrWritable s.mem m inv x (cpiModeOf s inv) then m x else s.mem x)
    (active : w ∈ cpiActiveInfos s.mem inv) (wr : cpiMetaAllowsWrite s.mem inv w = true)
    (bound : w.lamportsPtr.toNat + 8 < 2 ^ 64)
    (credit : (memReadU64 s.mem w.lamportsPtr).toNat ≤ (memReadU64 m w.lamportsPtr).toNat) :
    s.readU64 w.lamportsPtr ≤ t.readU64 w.lamportsPtr := by
  have gain := UInt64.le_iff_toNat_le.mpr credit
  rw [← memReadU64_eq_readU64 s]
  refine UInt64.le_trans gain (UInt64.le_of_eq ?_)
  rw [memReadU64_eq_readU64 { mem := m }]
  refine readU64_eq_of_memEqRange (by omega) ?_
  intro x hx
  have off : x - w.lamportsPtr < 8 := by
    apply UInt64.lt_iff_toNat_lt.mpr
    rw [u64_sub_toNat_noWrap hx.1]
    exact Nat.sub_lt_left_of_lt_add hx.1 hx.2
  have hit : cpiAddrWritable s.mem m inv x (cpiModeOf s inv) = true := by
    refine List.any_eq_true.mpr ⟨w, active, ?_⟩
    simp [cpiAccountWritable, cpiWriteWindowOf, wr, CpiWriteWindow.contains, gain, off]
  exact ((post x).trans (ite_eq_left hit)).symm

private theorem writable_info_local {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {s : SvmState} {slot u v : Ptr}
    (wr : cpiMetaAllowsWrite mem inv (tcInfo s u slot) = true) :
    cpiMetaAllowsWrite mem inv (tcInfo s v slot) = true :=
  wr

private theorem mirror_foreignLamLe {count : Nat} {token : Fin count}
    {b : TxSlotBundle c metas signers ix pid count} {src dst mint auth : Fin count}
    {a signersPtr : Ptr} {amount : UInt64} {s0 sA sPost : SvmState}
    (p : MirrorTransferPrep (token := token) b src dst mint auth a signersPtr amount hCpi s0 sA sPost)
    (nd : ∀ i, b.nonDup i = true) {dirty : List (Fin count)}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) :
    ForeignLamLe b sPost := by
  intro i foreign
  let addr := b.slotPtr i.val + ABI.accLamportsOffset
  obtain ⟨lo, hi, _, own, lam, -⟩ := SlotPtrFacts.of b (nd i)
  have : (8 : UInt64).toNat = 8 ∧ (88 : UInt64).toNat = 88 := ⟨rfl, rfl⟩
  have addrNat : addr.toNat = (b.slotPtr i.val).toNat + 72 := lam
  have below : addr.toNat + 8 < 2 ^ 64 := by
    unfold addr
    omega
  have hdr := b.hdr_unchanged_of_inDirtyDataSlots pre (nd i)
  have keep : s0.readU64 addr = (b.acct i).lamports := by
    refine Eq.trans (readU64_eq_of_memEqRange (by omega) ?_) (b.slot_info (nd i)).2.2.2.2.2.1
    rintro x ⟨xl, xh⟩
    exact (hdr x ⟨by omega, by omega⟩).symm
  by_cases writable : ∃ o, tcInfo sA (p.buf + o) (b.slotPtr i.val) ∈ p.inv.infos ∧
      cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA (p.buf + o) (b.slotPtr i.val)) = true
  case neg =>
    have eq : sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = (b.acct i).lamports := by
      refine Eq.trans (readU64_eq_of_memEqRange (by omega) ?_) keep
      rintro x ⟨xl, xh⟩
      refine p.keep nd pre hAbvA hPol hNe22 (by omega) fun k _ wr => ?_
      by_cases same : i = k
      · exact (writable (same ▸ wr)).elim
      · refine .inl fun ⟨kl, kh⟩ => ?_
        rcases TxCommitFrame.slotDisjoint same (nd i) (nd k) with sep | sep
        all_goals omega
    rw [eq]
    exact Nat.le_refl _
  obtain ⟨o, member, wr⟩ := writable
  have owner : memEq32 p.sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) p.inv.progKeyPtr = false := by
    have same := readPubkey_of_accMem (p := AccountView.ownerPtr (b.slotPtr i.val)) (by omega) (by omega) p.hPrepAbv
    rw [Bool.eq_false_iff, Ne, memEq32_iff_readPubkey p.sPrep, same, p.hProgKey22]
    exact fun eq => foreign ((b.slot_hdr_info_of_unchanged (nd i) hdr).2.1.symm.trans eq)
  have preLam : p.sPrep.readU64 addr = (b.acct i).lamports :=
    Eq.trans (readU64_eq_of_memEqRange (by omega) fun x hx => p.hPrepAbv x
      (Nat.le_trans (by omega) hx.1)) keep
  have hCredit : (memReadU64 p.sPrep.mem (b.slotPtr i.val + ABI.accLamportsOffset)).toNat ≤
      (memReadU64 p.proposedMem (b.slotPtr i.val + ABI.accLamportsOffset)).toNat := by
    have guard := (hPol.2 p.sPrep.mem p.proposedMem p.inv
      (fun h => absurd (p.hProgKey22.symm.trans ((isSplTokenV1Inv_iff_readPubkey p.sPrep p.inv).mp h)) (by decide))
      (fun h => absurd (p.hProgKey22.symm.trans ((isSystemProgInv_iff_readPubkey p.sPrep p.inv).mp h)) (by decide))
      (fun h => hNe22 (((isProgInv_iff_readPubkey pid p.sPrep p.inv).mp h).symm.trans p.hProgKey22))
      p.hHandCall).2.1 _ member wr owner
    refine guard ?_ ?_ ?_
    · intro w hw _ owned k hk
      obtain ⟨j, joff, fit, rfl⟩ := p.infoCases hw
      have ne : i ≠ j := fun eq => Bool.false_ne_true (owner.symm.trans (eq ▸ owned))
      obtain ⟨jl, jh, _, jo, jlam, je, jlen, jd, -⟩ := SlotPtrFacts.of b (nd j)
      have len : (sA.readU64 (b.slotPtr j.val + ABI.accDataLenOffset)).toNat = (b.acct j).data.size := by
        rw [readU64_eq_of_memEqRange (by omega) fun y hy =>
          hAbvA y (Nat.le_trans jl (Nat.le_trans (by omega) hy.1)),
          (b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd j))).2.2.1,
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have above := p.hBufNW
      have tag : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat ∧ (16 : UInt64).toNat = 16 ∧ (32 : UInt64).toNat = 32 ∧
          MAX_PERMITTED_DATA_INCREASE.toNat = 10240 ∧ ABI.maxPermittedDataIncrease.toNat = 10240 := by decide
      have := u64_add_toNat_noWrap (a := p.buf) (b := joff) (by omega)
      have := u64_add_toNat_noWrap (a := p.buf + joff) (b := 16) (by omega)
      have := u64_add_ofNat_toNat_noWrap (a := b.slotPtr i.val + ABI.accLamportsOffset) (k := k) (by omega)
      refine ⟨?_, ?_, ?_, fun _ => ?_⟩
      all_goals dsimp only [tcInfo, inSpanNat, inSpan, TxSlotBundle.dataPtr] at jd ⊢
      all_goals rcases TxCommitFrame.slotDisjoint ne (nd i) (nd j) with sep | sep
      all_goals omega
    · intro w hw _ dif k hk
      obtain ⟨j, _, _, rfl⟩ := p.infoCases hw
      have ne : i ≠ j := fun eq => dif (eq ▸ rfl)
      have := (SlotPtrFacts.of b (nd j)).lamEq
      have := u64_add_ofNat_toNat_noWrap (a := b.slotPtr i.val + ABI.accLamportsOffset) (k := k) (by omega)
      dsimp only [tcInfo, inSpan]
      rcases TxCommitFrame.slotDisjoint ne (nd i) (nd j) with sep | sep
      all_goals omega
    · intro w hw _ eq
      obtain ⟨j, _, _, rfl⟩ := p.infoCases hw
      by_cases ne : i = j
      · subst j
        exact owner
      have := (SlotPtrFacts.of b (nd j)).lamEq
      have same := congrArg UInt64.toNat eq
      dsimp only [tcInfo] at same
      rcases TxCommitFrame.slotDisjoint ne (nd i) (nd j) with sep | sep
      all_goals omega
  obtain ⟨idx, active⟩ := p.activeOf nd pre (i := i) (off := o) member wr
  have w := writable_info_local (mem := p.sPrep.mem) (inv := p.inv) (s := sA) (slot := b.slotPtr i.val)
    (u := p.buf + o) (v := p.buf + idx) wr
  have step := credit_word_local (s := p.sPrep) (t := sPost) (inv := p.inv) (m := p.proposedMem)
    (w := tcInfo sA (p.buf + idx) (b.slotPtr i.val)) p.hMemPost active w
  dsimp only [tcInfo] at step
  have hLeU := step below hCredit
  rw [← preLam]
  exact UInt64.le_iff_toNat_le.mp hLeU

theorem mirrorExecTransferChecked_ext_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {a signersPtr : Ptr} {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId) (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (hExec : mirrorExecTransferChecked (b.slotPtr 6) a amount decimals signersPtr sA = .ok () sPost) :
    sPost.stackSp = a - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → sPost.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sPost.mem x = s0.mem x) ∧
    ForeignLamLe b sPost ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner sPost (b.slotPtr j.val) = splToken2022ProgId) ∧
    (sA.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens → accCallerSigner s0 (b.slotPtr auth.val) = false →
      signersPtr ≠ 0 ∧ ∃ sPrep : SvmState, (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
        (∀ x, a.toNat ≤ x.toNat → sPrep.mem x = sA.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId
          (AccountView.keyPtr (b.slotPtr auth.val)) signersPtr 1 = true) := by
  have p := mirrorExecTransferChecked_prep (token := (6 : Fin 7)) b nd hHand0 hAH hAC hAPriv hASp hALo hAHi
    hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  have hBuf := p.hBuf344
  have : (8 : UInt64).toNat = 8 ∧ (32 : UInt64).toNat = 32 := ⟨rfl, rfl⟩
  have ownerOf (j : Fin 7) :
      readPubkey p.sPrep (AccountView.ownerPtr (b.slotPtr j.val)) = accOwner s0 (b.slotPtr j.val) := by
    obtain ⟨hLo, hHi, _, hOwn, -⟩ := SlotPtrFacts.of b (nd j)
    exact readPubkey_of_accMem (by omega) (by omega) p.hPrepAbv
  refine ⟨p.hSpPost.trans (p.hPrepSp.trans p.hBufEq), p.hHandPost.trans (p.hPrepHand.trans hHand0.symm),
    p.hCallerPost.trans p.hPrepCaller,
    fun x hx hNot => p.keep nd pre hAbvA hPol hNe22 hx fun k hk _ => Or.inl fun hf =>
      hNot ⟨k, List.mem_cons.mpr (hk.imp (congrArg _) fun h => List.mem_singleton.mpr (congrArg _ h)), nd k, hf⟩,
    fun j hNot x hx => ?_, mirror_foreignLamLe p nd pre hAbvA hPol hNe22,
    fun hGuard j hj hOwn22 => ?_, fun hLens hNotSig => ?_⟩
  · obtain ⟨hLo, hHi, _, hOwn, hLam, _, hLenP, _, -⟩ := SlotPtrFacts.of b (nd j)
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    all_goals refine p.keep nd pre hAbvA hPol hNe22 (by omega) fun k _ _ => ?_
    all_goals
      by_cases eqJK : j = k
      · subst eqJK
        exact Or.inr ⟨Bool.eq_false_iff.mpr fun hq => hNot ((ownerOf j).symm.trans
          (((memEq32_iff_readPubkey p.sPrep _ _).mp hq).trans p.hProgKey22)), fun hLamIn => by
          have := hLamIn.1
          have := hLamIn.2
          omega⟩
      · refine Or.inl fun hK => ?_
        have := hK.1
        have := hK.2
        rcases TxCommitFrame.slotDisjoint eqJK (nd j) (nd k) with hsep | hsep
        all_goals omega
  · obtain ⟨hLo, hHi, _, hOwn, -⟩ := SlotPtrFacts.of b (nd j)
    obtain ⟨ip, hMem⟩ : ∃ ip, tcInfo sA ip (b.slotPtr j.val) ∈ p.inv.infos := by
      rw [p.hInvInfos]
      rcases hj with rfl | rfl
      · exact ⟨p.buf + 104, List.Mem.head _⟩
      · exact ⟨p.buf + 216, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
    have kept := ((hGuard _ _ _ p.h22 p.hHandCall).metadata _ hMem).1
    exact (readPubkey_eq_of_memEqRange (by omega) fun y hy => by
      rw [p.hMemPost y, kept y hy, ite_self]
      exact p.hPrepAbv y (Nat.le_trans (by omega) hy.1)).trans hOwn22
  · have cert := CpiCallerTransport.callerSlotCert_of_serialized (m := false) b (nd auth) rfl
    have hSlot : AgaveAuto.CallerSlotConsistent p.sPrep (b.slotPtr auth.val) false :=
      cert.of_mem_eq (p.hPrepLens.trans hLens) fun x hx =>
        have hLo := CpiCallerFrame.CallerHeaderByte.input_le cert.valid hx
        (p.hPrepAbv x hLo).trans (pre x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hLo),
          fun hd => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b hd hx⟩))
    have hSome : (resolveKey (cpiInfoKey p.sPrep.mem) p.inv.infos
        (memReadPubkey p.sPrep.mem (AccountView.keyPtr (b.slotPtr auth.val)))).isSome = true :=
      List.find?_isSome.mpr ⟨tcInfo sA (p.buf + 272) (b.slotPtr auth.val), by
        rw [p.hInvInfos]
        exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), by
        simp only [beq_iff_eq]
        rfl⟩
    obtain ⟨info, hI⟩ := Option.isSome_iff_exists.mp hSome
    have ⟨hMem0, hKey0⟩ := cpi_find_some_mem_and_key _ _ _ _ hI
    have hMeta0 : CpiInvokeAuto.cpiMetaInfo p.sPrep.mem p.inv 3 = some info := by
      unfold CpiInvokeAuto.cpiMetaInfo resolveCpiInfo cpiInfoPool
      rw [p.hMetas]
      change resolveKey (cpiInfoKey p.sPrep.mem) (p.inv.infos ++ cpiExecSlotInfos p.inv)
        (memReadPubkey p.sPrep.mem (AccountView.keyPtr (b.slotPtr auth.val))) = some info
      unfold resolveKey at hI ⊢
      rw [List.find?_append, hI]
      rfl
    obtain ⟨k, o, -, rfl⟩ := p.infoCases hMem0
    obtain rfl : k = auth := p.keyInj nd pre ((memEq32_iff_memReadPubkey ..).mpr hKey0)
    obtain ⟨info, hRes, rights⟩ := CpiInvokeAuto.resolveMeta (i := 3) p.hPrivOk
      (show _ = some (expectedCpiMeta (b.slotPtr k.val) 0 1) from p.hMetas ▸ rfl) (Or.inr ⟨_, hMeta0⟩)
      fun info' hInfo' => Option.some.inj (hMeta0.symm.trans hInfo') ▸
        hSlot.to_match (u := p.sPrep) (fun _ _ => rfl) (p.hInvEq ▸ rfl) rfl rfl
    obtain rfl := Option.some.inj (hMeta0.symm.trans hRes)
    have hF' : (cpiCallerPrivileges p.inv.callerSlotPrivileges p.sPrep.mem
        (tcInfo sA (p.buf + o) (b.slotPtr k.val))).1 = false := by
      have sfk := SlotPtrFacts.of b (nd k)
      have := sfk.hi
      rw [p.hInvEq, p.hPrepPriv]
      exact accCallerSigner_false_of_cpi rfl rfl sfk.lo (by omega) p.hPrepAbv hNotSig
    have hSigned := (rights.signer rfl).resolve_left fun h => Bool.false_ne_true (hF'.symm.trans h)
    rw [show p.inv.callerProgramId = s0.callerProgramId from p.hInvEq ▸ p.hPrepCaller,
      show p.inv.seedsPtr = signersPtr from p.hInvEq ▸ rfl,
      show p.inv.seedsLen = if signersPtr == 0 then 0 else 1 from p.hInvEq ▸ rfl] at hSigned
    have hNz : signersPtr ≠ 0 := fun hz => by simp [hz, cpiSignedBySeeds] at hSigned
    simp only [beq_false_of_ne hNz, Bool.false_eq_true, ↓reduceIte] at hSigned
    exact ⟨hNz, p.sPrep, p.hPrepAbv,
      fun x hx => p.hPrepOut x fun hin => Nat.not_lt_of_ge (hBuf ▸ hx) hin.2, hSigned⟩
private theorem sub344 {a s : UInt64} {n : Nat} (h : a.toNat + n = s.toNat) (ha : 344 ≤ a.toNat) (k : UInt64)
    (hk : k.toNat = 344 + n) : a - 344 = s - k := by
  apply UInt64.toNat_inj.mp
  have : (344 : UInt64).toNat = 344 := rfl
  rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]
  omega
private theorem dirty01_frame {b : Slots c metas signers ix pid} {s t : SvmState} {dirty : List (Fin 7)}
    (fr : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) {x : Ptr}
    (hx : ACC_MEM_LO.toNat ≤ x.toNat) (h : ¬ b.inDirtyDataSlots [0, 1] x) : t.mem x = s.mem x :=
  fr x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx),
    fun ⟨i, hi, hn, hp⟩ => h ⟨i, List.map_subset (f := Fin.val) sub hi, hn, hp⟩⟩)
theorem tokenTransferChecked_tok22_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {amount : UInt64} {dec : UInt8} {s0 t : SvmState} {dirty : List (Fin 7)}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand : s0.cpiHandler = hCpi) (_hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    t.stackSp = s0.stackSp - 376 ∧ t.cpiHandler = s0.cpiHandler ∧ t.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        t.mem x = s0.mem x) ∧
    ForeignLamLe b t ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner t (b.slotPtr j.val) = splToken2022ProgId) := by
  obtain ⟨a, sA, hASpEq, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, hA0, hA1, hA2, hA3, hExec⟩ :=
    unsigned_prep_sA (token := (6 : Fin 7)) b hSpLo hSpHi run
  obtain ⟨hSp, hH, hC, hFr, hKeep, funds, hGuard, _⟩ := mirrorExecTransferChecked_ext_frame b nd
    hPol hNe22 pre hHand hAH hAC hAPriv hASp hALo hAHi
      hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  exact ⟨hSp.trans (sub344 hASpEq hALo 376 rfl), hH, hC, hFr, hKeep, funds, hGuard⟩
theorem tokenTransferCheckedSigned_tok22_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand : s0.cpiHandler = hCpi) (hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hPriv : s0.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hLens : s0.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    t.stackSp = s0.stackSp - 448 ∧ t.cpiHandler = s0.cpiHandler ∧ t.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        t.mem x = s0.mem x) ∧
    ForeignLamLe b t ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner t (b.slotPtr j.val) = splToken2022ProgId) ∧
    (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  obtain ⟨a, sA, hASpEq, hALo, hAHi, hAH, hAC, hAPriv, hALens, hASp, hAbvA, hA0, hA1, hA2, hA3, hPdaBuf, hExec⟩ :=
    signed_prep_sA (token := (6 : Fin 7)) b hSpLo hSpHi run
  obtain ⟨hSp, hH, hC, hFr, hKeep, funds, hGuard, hSignedPda⟩ := mirrorExecTransferChecked_ext_frame b nd
    hPol hNe22 pre hHand hAH hAC hAPriv hASp hALo hAHi
      hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  refine ⟨hSp.trans (sub344 hASpEq hALo 448 rfl), hH, hC, hFr, hKeep, funds, hGuard, fun hNotMem => ?_⟩
  obtain ⟨_, sPrep, hPrepAbv, hPrepA, hSeeds⟩ := hSignedPda (hALens.trans hLens)
    ((Bool.not_eq_true _).mp (mt (callerFlags b nd auth hPriv).1.mp hNotMem))
  obtain ⟨hLoAuth, hHiAuth, hKeyAuth, -⟩ := SlotPtrFacts.of b (nd auth)
  have hDerive := (pda3_derive_from_buf (s := sPrep) (s0 := s0) (by omega) (by omega) hSeedLo hSeedNW
    (by omega) (by omega) hPrepAbv (pda3Buf_transfer (by omega) (fun x hx => hPrepA x (by
      unfold inSpanNat at hx
      omega)) hPdaBuf) (hCaller ▸ hSeeds)).1
  rwa [show readPubkey s0 (AccountView.keyPtr (b.slotPtr auth.val)) = b.key auth from
    (b.slot_hdr_info_of_unchanged (nd auth) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd auth))).1] at hDerive
/-- A slot whose owner, length, and data bytes agree with the serialized pre-state and whose
    lamports do not decrease commits to an account with the old owner, old data, and `a.lamports ≤ a'.lamports`. -/
theorem keep_of_mem_lam {n : Nat} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n}
    (nd : b.nonDup i = true) {post : SvmState} (funded : ExistingFunded c metas)
    (lamLe : ∀ a, c.accts (b.key i) = some a →
      a.lamports.toNat ≤ (post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset)).toNat)
    (hAg : ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
        post.mem x = b.sPre.mem x) :
    ∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data ∧ a.lamports.toNat ≤ a'.lamports.toNat := by
  obtain ⟨_, hHi, _, hOwn, _, _, hLenP, _, _, hOwnPre, hLenPre, hLenNat⟩ := SlotPtrFacts.of b nd
  have : (8 : UInt64).toNat = 8 := rfl
  have hDlen := (readU64_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inr
    ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩)).trans hLenPre
  intro a ha
  rcases hw : metaIsWritable metas (b.key i) with _ | _
  · have hro := commitTx_readOnly_eq c metas signers post hw
    exact ⟨a, hro.trans ha, rfl, rfl, Nat.le_refl _⟩
  · have hLe := lamLe a ha
    have nz : post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 := by
      intro hZ
      rw [hZ] at hLe
      exact funded _ hw _ ha (UInt64.toNat_inj.mp (Nat.eq_zero_of_le_zero hLe))
    have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ nz
      ((readPubkey_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inl hx)).trans hOwnPre)
      ((congrArg UInt64.toNat hDlen).trans (hLenPre ▸ hLenNat))
    have hEqA : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
    have hLamPost : ((commitTx c metas signers post).acctOrEmpty (b.key i)).lamports =
        post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) := by
      have hW := (commitTx_writable_at_slot_some c metas signers post hw
        (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd) rd.lookup).2
      unfold Chain.acctOrEmpty
      rw [rd.lookup, hW, readChainAcctFromSlot_lamports]
      rfl
    refine ⟨_, rd.lookup, rd.owner_eq.trans (congrArg ChainAcct.owner hEqA), ?_, hLamPost ▸ hLe⟩
    rw [← hEqA, rd.data_eq]
    refine byteArray_ext_of_read_eq (readByteArray_size _ _ _) fun j hj => ?_
    have hj' : j < (b.acct i).data.size := Nat.lt_of_lt_of_eq hj (readByteArray_size _ _ _)
    have := (SlotPtrFacts.of b nd).dataAdd (k := j) (by omega)
    rw [byteArrayRead_readByteArray post _ _ j hj']
    exact (hAg _ (Or.inr ⟨by omega, by omega⟩)).trans ((ConstructiveChainAuto.slotFacts b i.isLt nd).data j hj')

/-- A slot whose owner field, length field and data bytes all agree with the serialized pre-state commits to an
    account with the old owner and the old data (lamports are not constrained). -/
theorem keep_of_mem {n : Nat} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n} (nd : b.nonDup i = true)
    {post : SvmState}
    (live : metaIsWritable metas (b.key i) = true → ∀ a, c.accts (b.key i) = some a →
      post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0)
    (hAg : ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) → post.mem x = b.sPre.mem x) :
    (∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data) ∧
    (c.accts (b.key i) = none → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
      a'.owner = Pubkey.zero ∧ a'.data.size = 0) := by
  obtain ⟨_, hHi, _, hOwn, _, _, hLenP, _, _, hOwnPre, hLenPre, hLenNat⟩ := SlotPtrFacts.of b nd
  have : (8 : UInt64).toNat = 8 := rfl
  have hDlen := (readU64_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inr
    ⟨Nat.le_trans (by omega) hx.1, Nat.lt_of_lt_of_le hx.2 (by omega)⟩)).trans hLenPre
  rcases hw : metaIsWritable metas (b.key i) with _ | _
  · have hro := commitTx_readOnly_eq c metas signers post hw
    exact ⟨fun a ha => ⟨a, hro.trans ha, rfl, rfl⟩, fun hNone a' ha' => nomatch hNone.symm.trans (hro.symm.trans ha')⟩
  by_cases nz : post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0
  case neg =>
    exact ⟨fun a ha => (nz (live hw a ha)).elim, fun _ _ ha =>
      (nz (commitTx_writable_at_slot_some c metas signers post hw
        (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd) ha).1).elim⟩
  have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ nz
    ((readPubkey_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inl hx)).trans hOwnPre)
    ((congrArg UInt64.toNat hDlen).trans (hLenPre ▸ hLenNat))
  refine ⟨fun a ha => ?_, fun hNone a' ha' => ?_⟩
  · have hEqA : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
    refine ⟨_, rd.lookup, rd.owner_eq.trans (congrArg ChainAcct.owner hEqA), ?_⟩
    rw [← hEqA, rd.data_eq]
    refine byteArray_ext_of_read_eq (readByteArray_size _ _ _) fun j hj => ?_
    have hj' : j < (b.acct i).data.size := Nat.lt_of_lt_of_eq hj (readByteArray_size _ _ _)
    have := (SlotPtrFacts.of b nd).dataAdd (k := j) (by omega)
    rw [byteArrayRead_readByteArray post _ _ j hj']
    exact (hAg _ (Or.inr ⟨by omega, by omega⟩)).trans ((ConstructiveChainAuto.slotFacts b i.isLt nd).data j hj')
  · cases ha'.symm.trans rd.lookup
    exact ⟨rd.owner_eq.trans (by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]),
      rd.data_size_eq.trans (by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone])⟩
theorem dirty01_preserves_tokSlot (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1]) {s t : SvmState} {dirty : List (Fin 7)}
    (tail : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) :
    ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) → t.mem x = s.mem x :=
  fun x hx =>
  have hHi := (SlotPtrFacts.of b (nd i)).hi
  have hclean : i ∉ dirty := fun h => hiN (List.mem_map_of_mem (sub i h))
  have : ABI.accDataLenOffset.toNat = 80 ∧ FrameAuto.slotSize b i = 88 + (b.acct i).data.size + 10240 := ⟨rfl, rfl⟩
  have hsz : (UInt64.ofNat (8 + (b.acct i).data.size)).toNat = 8 + (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  hx.elim (fun h => (AgaveAuto.cleanSlot_unchanged tail (FrameAuto.slot_subspan (nd i)
      (Nat.le_add_right_of_le (Nat.le_add_right_of_le (by decide)))) (nd i) hclean x h).symm)
    (fun h => (AgaveAuto.cleanSlot_unchanged tail (FrameAuto.slot_subspan (nd i) (by omega))
      (nd i) hclean x ⟨h.1, hsz.symm ▸ h.2⟩).symm)
theorem accOwner_eq_of_dirty01 (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1]) {s : SvmState} {dirty : List (Fin 7)}
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) :
    accOwner s (b.slotPtr i.val) = (b.acct i).owner :=
  have sf := SlotPtrFacts.of b (nd i)
  have := sf.hi
  have := sf.ownEq
  (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    dirty01_preserves_tokSlot b nd hiN pre sub x (Or.inl hx)).trans sf.ownPre
private theorem FrameSlots.of_dirty01 (b : Slots c metas signers ix pid) {src dst : Fin 7} {s t post : SvmState}
    {d1 d2 : List (Fin 7)}
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b d1)) (sub1 : ∀ n ∈ d1, n ∈ [0, 1])
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (tail : MemStackOr t post (TxCommitFrame.dirtyData b d2)) (sub2 : ∀ n ∈ d2, n ∈ [0, 1]) :
    FrameSlots b src dst b.sPre post := fun x hx h =>
  (dirty01_frame tail sub2 hx (not_or.mp h).1).trans
    ((hFr x hx (not_or.mp h).2).trans (dirty01_frame pre sub1 hx (not_or.mp h).1))
theorem xfer_slots_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} {s t : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (d : StateSlot b i codec.size) (hs : i ≠ src) (ht : i ≠ dst) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  codec.read_local d.span (clean_of_dirtySlots2 nd hFr
    (FrameAuto.slot_data_span (nd i) (Nat.le_trans d.fits (Nat.le_add_right _ _))) hs ht)
theorem pda_from_dex_key {b : Slots c metas signers ix pid} {s : SvmState} {dirty : List (Fin 7)}
    (nd : b.nonDup 0 = true) (frame : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    {src : Fin 7} {bump : UInt8}
    (hpda : b.key src ∉ signers → pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s (b.slotPtr 0)) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key src)) : b.key src ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key src) :=
  fun hn => ⟨bump, (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1 ▸ hpda hn⟩
abbrev legLayout := ArrayLayout.ofTypedStructArray portfolioLayout (by decide)
theorem legLens : StructArrayLens legLayout Leg.read :=
  StructArrayLens.ofStruct legLayout Leg.size (by decide) (by decide) Leg.read_congr
abbrev SameLegs (b : Slots c metas signers ix pid) (s t : SvmState) := ∀ j, j < legLayout.cap →
  Leg.read t (legLayout.elemPtr (b.dataPtr 1) j) = Leg.read s (legLayout.elemPtr (b.dataPtr 1) j)
private theorem legs_of_agree {b : Slots c metas signers ix pid} {s t : SvmState} (nd : b.nonDup 1 = true)
    (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (h : FrameAuto.WithinSlot b 1 (b.dataPtr 1) legLayout.totalSizeU64 →
      AccMemUnchanged s t (b.dataPtr 1) legLayout.totalSizeU64) : SameLegs b s t := by
  have span := FrameAuto.slot_data_span (w := legLayout.totalSizeU64) nd
    (Nat.le_trans (legLayout.totalSizeU64_toNat.symm ▸ fit) (Nat.le_add_right _ _))
  have valid := FrameAuto.slot_spanValid span nd
  exact fun j hj => legLens.readElem_eq_of_accMemUnchanged valid hj
    fun x hx => h span x (legLayout.elemSpan_sub_totalSpan valid hj hx)
theorem legs_of_clean {b : Slots c metas signers ix pid} {s t : SvmState} {dirty : List (Fin 7)}
    (nd : b.nonDup 1 = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (frame : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (clean : 1 ∉ dirty := by decide) : SameLegs b s t :=
  legs_of_agree nd fit fun span => AgaveAuto.cleanSlot_unchanged frame span nd clean
theorem legs_of_slots_transfer {b : Slots c metas signers ix pid} {s t : SvmState} {src dst : Fin 7}
    (nd : ∀ i, b.nonDup i = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (hs : (1 : Fin 7) ≠ src := by decide) (hd : (1 : Fin 7) ≠ dst := by decide) : SameLegs b s t :=
  legs_of_agree (nd 1) fit fun span => clean_of_dirtySlots2 nd hFr span hs hd
theorem commit_legs {b : Slots c metas signers ix pid} {post : SvmState}
    (rd : TxCommitFrame.SlotReadback b post 1) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (same : SameLegs b b.sPre post) : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
      ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j := by
  refine ⟨_, rd.lookup, fun j hj => ?_⟩
  have pre := StructArrayLens.readElem_serializeTx_codec (L := legLayout) (svm_codec Leg) b
    rd.writable.1 fit (by decide) hj
  exact ((rd.readArray portfolioLayout fit).2 j hj).trans ((same j hj).trans pre)
/-- Bundled Token-2022 vault slot context carrying non-dup proofs, funding, state slots, and program guards. -/
structure Tok22Ctx {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pid : Pubkey} {α : Type} (codec : TypedStructCodec α) (b : Slots c metas signers ix pid) : Prop where
  nd : ∀ i, b.nonDup i = true
  funded : ExistingFunded c metas
  dex : StateSlot b 0 Dex.size
  acct : StateSlot b 1 codec.size
  tok22 : b.key 6 = splToken2022ProgId
  ne22 : pid ≠ splToken2022ProgId
private theorem tok22_finalize {α : Type} {codec : TypedStructCodec α}
    {b : Slots c metas signers ix pid} (ctx : Tok22Ctx codec b)
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {s t post : SvmState}
    {d1 d2 : List (Fin 7)} (hsN : src.val ∉ [0, 1]) (hdN : dst.val ∉ [0, 1])
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b d1)) (sub1 : ∀ n ∈ d1, n ∈ [0, 1])
    (hKeep : ∀ j : Fin 7, accOwner s (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x : UInt64,
      (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) → t.mem x = s.mem x)
    (funds : ForeignLamLe b t)
    (hGuard : Token2022RuntimeGuard pid hCpi → ∀ j : Fin 7, j = src ∨ j = dst →
      accOwner s (b.slotPtr j.val) = splToken2022ProgId → accOwner t (b.slotPtr j.val) = splToken2022ProgId)
    (tail : MemStackOr t post (TxCommitFrame.dirtyData b d2)) (sub2 : ∀ n ∈ d2, n ∈ [0, 1])
    (frSlots : FrameSlots b src dst b.sPre post)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (preserve : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    VaultResult codec b src dst mint amount du au hCpi post := by
  have dp := Dex.readBytes_eq_read_pre b (ctx.nd 0) ctx.dex.fits
  have rbD := core_readback_slots b ctx.nd frSlots (fun h => hsN (h ▸ by decide)) (fun h => hdN (h ▸ by decide))
    ctx.dex.writable (ctx.funded _ ctx.dex.writable _ ctx.dex.present)
  have rbA := core_readback_slots b ctx.nd frSlots (fun h => hsN (h ▸ by decide)) (fun h => hdN (h ▸ by decide))
    ctx.acct.writable (ctx.funded _ ctx.acct.writable _ ctx.acct.present)
  have hdr : Dex.readBytes ((commitTx c metas signers post).acctOrEmpty (b.key 0)).data = Dex.read post (b.dataPtr 0) :=
    rbD.readStruct (svm_codec Dex) ctx.dex.fits
  have hOwnerEq : Token2022RuntimeGuard pid hCpi →
      ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner = splToken2022ProgId →
        ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' → a'.owner = splToken2022ProgId := by
    intro hGuard' i hi hOwn22 a' ha'
    rcases hw : metaIsWritable metas (b.key i) with _ | _
    · rw [commitTx_readOnly_eq c metas signers post hw] at ha'
      exact AgaveAuto.acctOrEmpty_eq_of_lookup ha' ▸ hOwn22
    · rw [(commitTx_writable_at_slot_some c metas signers post hw
        (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i (ctx.nd i)) ha').2, readChainAcctFromSlot_owner]
      obtain ⟨_, hHi, _, hOwn, -⟩ := SlotPtrFacts.of b (ctx.nd i)
      have : accOwner post (b.slotPtr i.val) = accOwner t (b.slotPtr i.val) := readPubkey_eq_of_memEqRange (by omega)
        fun x hx => dirty01_preserves_tokSlot b ctx.nd (hi.elim (· ▸ hsN) (· ▸ hdN)) tail sub2 x (Or.inl hx)
      change accOwner post (b.slotPtr i.val) = splToken2022ProgId
      rw [this]
      exact hGuard hGuard' i hi (by rwa [accOwner_eq_of_dirty01 b ctx.nd (hi.elim (· ▸ hsN) (· ▸ hdN)) pre sub1])
  refine ⟨⟨Or.inr ctx.tok22, frSlots, hd, ha,
    ⟨_, rbD.lookup, rbD.owner_eq, rbD.data_size_eq, hdr.trans (hd.trans (congrArg du dp.symm))⟩,
    fun h => ⟨_, rbD.lookup, rbD.owner_eq, rbD.data_size_eq, hdr ▸ (hd ▸ preserve) (dp ▸ h)⟩,
    ⟨_, rbA.lookup, rbA.owner_eq, rbA.data_size_eq,
      (rbA.readStruct codec ctx.acct.fits).trans (ha.trans (congrArg au (ctx.acct.readPre codec (ctx.nd 1)).symm))⟩,
    fun hSpl => absurd (hSpl.symm.trans ctx.tok22) (by decide),
    fun _ i hi hNot22 => keep_of_mem (ctx.nd i) (funds.live ctx.funded i hNot22 tail (ctx.nd i)) fun x hx =>
      (dirty01_preserves_tokSlot b ctx.nd (hi.elim (· ▸ hsN) (· ▸ hdN)) tail sub2 x hx).trans
        ((hKeep i (by rwa [accOwner_eq_of_dirty01 b ctx.nd (hi.elim (· ▸ hsN) (· ▸ hdN)) pre sub1]) x hx).trans
          (dirty01_preserves_tokSlot b ctx.nd (hi.elim (· ▸ hsN) (· ▸ hdN)) pre sub1 x hx)),
    fun _ i hi hNot22 => keep_of_mem_lam (ctx.nd i) ctx.funded (funds.le i hNot22 tail (ctx.nd i)) fun x hx =>
      (dirty01_preserves_tokSlot b ctx.nd (hi.elim (· ▸ hsN) (· ▸ hdN)) tail sub2 x hx).trans
        ((hKeep i (by rwa [accOwner_eq_of_dirty01 b ctx.nd (hi.elim (· ▸ hsN) (· ▸ hdN)) pre sub1]) x hx).trans
          (dirty01_preserves_tokSlot b ctx.nd (hi.elim (· ▸ hsN) (· ▸ hdN)) pre sub1 x hx)),
    fun _ hGuard' i hi hOwn22 a' ha' eqPid => ctx.ne22 (eqPid.symm.trans (hOwnerEq hGuard' i hi hOwn22 a' ha')),
    fun _ => hOwnerEq,
    fun k old h0 h1 hs hd hk => ⟨old, (other_slots b ctx.funded frSlots h0 h1 hs hd).1 old hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other_slots b ctx.funded frSlots h0 h1 hs ht).2⟩,
    fun hSpl => absurd (hSpl.symm.trans ctx.tok22) (by decide)⟩
private theorem signedWithdraw_tok22_core {α : Type} {codec : TypedStructCodec α} {sl : TransferSlots}
    {b : Slots c metas signers ix pid} (ctx : Tok22Ctx codec b) (hPol : CpiPolicyAgave pid hCpi)
    {s2 post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens s2)
    (fw : MemStackOr b.sPre s2 (TxCommitFrame.dirtyData b [1, 0]))
    (hd : Dex.read s2 (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read s2 (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr sl.vault.val)
      (b.slotPtr sl.mint.val) (b.slotPtr sl.counterparty.val) (b.slotPtr sl.vault.val)
      amount (Dex.read s2 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s2 (b.dataPtr 0)).vaultBump s2 = .ok () post) :
    (b.key sl.vault ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key sl.vault)) ∧
    VaultResult codec b sl.vault sl.counterparty sl.mint amount du au hCpi post ∧
    FrameSlots b sl.vault sl.counterparty b.sPre post ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [sl.vault.val, sl.counterparty.val] x →
      post.mem x = s2.mem x) := by
  obtain ⟨_, hCpiS, hCalS, hPrivS, hLensS, hSpLo, hSpHi⟩ := signer
  obtain ⟨hLo0, hHi0, hKey0, -⟩ := SlotPtrFacts.of b (ctx.nd 0)
  have h0v : (0 : Fin 7).val = 0 := rfl
  rw [h0v] at hLo0 hHi0 hKey0
  obtain ⟨_, _, _, hFr, hKeep, funds, hGuard, hpda⟩ := tokenTransferCheckedSigned_tok22_frame b ctx.nd (src := sl.vault)
    (dst := sl.counterparty) (mint := sl.mint) (auth := sl.vault) hPol ctx.ne22 fw
    hCpiS hCalS hPrivS hLensS hSpLo hSpHi (by omega) (by omega)
    ((b.slot_hdr_info_of_unchanged (ctx.nd 6) (b.hdr_unchanged_of_inDirtyDataSlots fw (ctx.nd 6))).1.trans ctx.tok22)
    hXfer
  have frSlots := FrameSlots.of_dirty01 b fw (by decide) hFr (d2 := []) (fun _ _ => rfl) (by simp)
  exact ⟨pda_from_dex_key (ctx.nd 0) fw hpda,
    tok22_finalize ctx hvN hcN (d1 := [1, 0]) fw (by decide) hKeep funds hGuard
      (d2 := []) (fun _ _ => rfl) (by simp) frSlots
      ((xfer_slots_keeps_state (svm_codec Dex) ctx.nd hFr ctx.dex (fun h => hvN (h ▸ by decide))
        (fun h => hcN (h ▸ by decide))).trans hd) ((xfer_slots_keeps_state codec ctx.nd hFr ctx.acct
        (fun h => hvN (h ▸ by decide)) (fun h => hcN (h ▸ by decide))).trans ha) hCon,
    frSlots, hFr⟩
theorem marketWithdraw_tok22_res {sl : TransferSlots}
    {b : Slots c metas signers ix pid} (ctx : Tok22Ctx (svm_codec Market) b) (hPol : CpiPolicyAgave pid hCpi)
    {s1 s2 post : SvmState} {amount : UInt64} {du : Dex → Dex} {mu : Market → Market}
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens s2)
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
  obtain ⟨hpda, res, _, _⟩ := signedWithdraw_tok22_core (sl := sl) ctx hPol
    hvN hcN signer fw (hd2.trans (congrArg du midD))
    (midM.trans (hm1.trans (congrArg mu (readCpi Market.read b (b.dataPtr 1))))) hCon hXfer
  exact ⟨hpda, res⟩
theorem deposit_tok22_common {s : SvmState} {α : Type} {codec : TypedStructCodec α}
    {b : Slots c metas signers ix pid} (ctx : Tok22Ctx codec b) (hPol : CpiPolicyAgave pid hCpi)
    {t post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α} {dirty : List (Fin 7)}
    (mem : s.mem = b.sPre.mem) (sp : s.stackSp = STACK_MEM_HI) (hand : s.cpiHandler = hCpi)
    (caller : s.callerProgramId = pubkeyToBytes pid) (key : accKey s (b.slotPtr 6) = splToken2022ProgId)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount (Dex.read s (b.dataPtr 0)).decimals
      s = .ok () t)
    (fwrites : MemStackOr t post (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1])
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read t (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read t (b.dataPtr 1)))
    (hCon : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) →
      Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → t.mem x = s.mem x) ∧
    Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post := by
  have hPreCpi : MemStackOr b.sPre s (TxCommitFrame.dirtyData b []) :=
    fun x _ => congrFun mem x
  obtain ⟨_, _, _, hFr, hKeep, funds, hGuard⟩ := tokenTransferChecked_tok22_frame b ctx.nd (src := 3) (dst := 5)
    (mint := 4) (auth := 2) hPol ctx.ne22 hPreCpi hand caller (sp ▸ by decide)
    (Nat.le_of_eq (congrArg UInt64.toNat sp)) key hXfer
  have frSlots := FrameSlots.of_dirty01 b hPreCpi (by simp) hFr fwrites sub
  have preD : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (xfer_slots_keeps_state (svm_codec Dex) ctx.nd hFr ctx.dex (by decide) (by decide)).trans
      (Dex.read_eq_of_mem_agree ctx.dex.span fun x _ => congrFun mem.symm x)
  have preA : codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) :=
    (xfer_slots_keeps_state codec ctx.nd hFr ctx.acct (by decide) (by decide)).trans
      (codec.read_local ctx.acct.span fun x _ => congrFun mem.symm x)
  exact ⟨frSlots, hFr, preD, preA, tok22_finalize ctx (by decide) (by decide) hPreCpi
    (by simp) hKeep funds hGuard fwrites sub frSlots (hd.trans (congrArg du preD)) (ha.trans (congrArg au preA))
    (hCon preD)⟩
theorem deposit_tok22_postWrite {sMid post : SvmState} {α : Type} {codec : TypedStructCodec α}
    {b : Slots c metas signers ix pid} (ctx : Tok22Ctx codec b) (hPol : CpiPolicyAgave pid hCpi)
    {amount : UInt64} {dec : UInt8} {du : Dex → Dex} {au : α → α}
    (fw : MemStackOr b.sPre sMid (TxCommitFrame.dirtyData b [1, 0]))
    (hand : sMid.cpiHandler = hCpi) (caller : sMid.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 376 ≤ sMid.stackSp.toNat) (hSpHi : sMid.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec sMid = .ok () post)
    (hd : Dex.read sMid (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read sMid (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → post.mem x = sMid.mem x) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post := by
  have tk : accKey sMid (b.slotPtr 6) = splToken2022ProgId :=
    (b.slot_hdr_info_of_unchanged (ctx.nd 6) (b.hdr_unchanged_of_inDirtyDataSlots fw (ctx.nd 6))).1.trans ctx.tok22
  obtain ⟨_, _, _, hFr, hKeep, hF22, hGuard⟩ := tokenTransferChecked_tok22_frame b ctx.nd (src := 3) (dst := 5)
    (mint := 4) (auth := 2) hPol ctx.ne22 fw hand caller hSpLo hSpHi tk hXfer
  have frSlots := FrameSlots.of_dirty01 b fw (by decide) hFr (d2 := []) (fun _ _ => rfl) (by simp)
  have postD := xfer_slots_keeps_state (svm_codec Dex) ctx.nd hFr ctx.dex (by decide) (by decide)
  have postA := xfer_slots_keeps_state codec ctx.nd hFr ctx.acct (by decide) (by decide)
  exact ⟨frSlots, hFr, tok22_finalize ctx (by decide) (by decide)
    fw (by decide) hKeep hF22 hGuard (d2 := []) (fun _ _ => rfl) (by simp) frSlots
    (postD.trans hd) (postA.trans ha) hCon⟩
theorem withdrawCollateral_tok22_res
    {b : Slots c metas signers ix pid} (ctx : Tok22Ctx (svm_codec PortfolioHeader) b)
    (hPol : CpiPolicyAgave pid hCpi)
    {s3 s4 post : SvmState} {amount : UInt64} {du : Dex → Dex} {pu : PortfolioHeader → PortfolioHeader}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens s4)
    (fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]))
    (preD : Dex.read s3 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0))
    (preP : PortfolioHeader.read s3 (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1))
    (midP : PortfolioHeader.read s4 (b.dataPtr 1) = pu (PortfolioHeader.read s3 (b.dataPtr 1)))
    (hd4 : Dex.read s4 (b.dataPtr 0) = du (Dex.read s3 (b.dataPtr 0)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (hLegsPre : SameLegs b b.sPre s4)
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
      (b.slotPtr 3) (b.slotPtr 5) amount (Dex.read s4 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s4 (b.dataPtr 0)).vaultBump s4 = .ok () post) :
    (b.key 5 ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key 5)) ∧
    VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount du pu hCpi post ∧
    (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
      ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) := by
  obtain ⟨hpda, res, frSlots, hFr⟩ := signedWithdraw_tok22_core (sl := vaultSlots) ctx hPol
    (by decide) (by decide) signer fw (hd4.trans (congrArg du preD)) (midP.trans (congrArg pu preP)) hCon hXfer
  exact ⟨hpda, res, commit_legs (core_readback_slots b ctx.nd frSlots (by decide) (by decide) ctx.acct.writable
    (ctx.funded _ ctx.acct.writable _ ctx.acct.present)) fit
    fun j hj => (legs_of_slots_transfer ctx.nd fit hFr (by decide) (by decide) j hj).trans (hLegsPre j hj)⟩
theorem transferPatches_in_footprint {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {p : Token2022Cpi.Patch}
    (hNoDst : Token2022Cpi.transferFeeAmountOffOpt mem dst = none)
    (hp : p ∈ Token2022Cpi.transferPatches mem inv src mint dst auth) {x : Ptr}
    (hIn : inSpanNat p.base p.size x) :
    inSpan (src.dataPtr + 64) 8 x ∨ inSpan (dst.dataPtr + 64) 8 x ∨
    inSpan (src.dataPtr + 72) 36 x ∨ inSpan (src.dataPtr + 121) 8 x := by
  unfold Token2022Cpi.transferPatches at hp
  split at hp
  · cases hp
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((rfl | rfl) | hEx) | hW
    · exact Or.inl hIn
    · exact Or.inr (Or.inl hIn)
    · split at hEx
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hEx
        rcases hEx with rfl | hZ
        · exact Or.inr (Or.inr (Or.inr hIn))
        · split at hZ
          · obtain rfl := List.mem_singleton.mp hZ
            exact Or.inr (Or.inr (Or.inl hIn))
          · cases hZ
      · cases hEx
    · split at hW
      · cases hW
      · rw [hNoDst] at hW
        cases hW
private theorem tokenDataByte_not_inSpan {b : Slots c metas signers ix pid} {i j : Fin 7}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true) {offw lenw k : Nat}
    (hLen : offw + lenw ≤ 10240) (hk : k ≤ 10240)
    (hSep : (b.slotPtr i.val).toNat + k < (b.slotPtr j.val).toNat + offw ∨
      (b.slotPtr j.val).toNat + offw + lenw ≤ (b.slotPtr i.val).toNat + k) :
    ¬ inSpan (b.dataPtr j.val + UInt64.ofNat offw) (UInt64.ofNat lenw) (b.dataPtr i.val + UInt64.ofNat k) := by
  have hlo := (SlotPtrFacts.of b nj).dataAdd (k := offw) (by omega)
  have hkp := (SlotPtrFacts.of b ni).dataAdd (k := k) (by omega)
  have hln : (UInt64.ofNat lenw).toNat = lenw := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold inSpan
  omega
private theorem mirrorPrep_mainByte_safe {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} {mem mem' : UInt64 → UInt8}
    (hi : i = src ∨ i = dst)
    (hSrcSz : 165 ≤ (b.acct src).data.size ∧ (b.acct src).data.size < 178)
    (hDstSz : 165 ≤ (b.acct dst).data.size ∧ (b.acct dst).data.size < 178)
    (separated : (b.dataPtr src.val).toNat + (b.acct src).data.size ≤ (b.dataPtr dst.val).toNat ∨
      (b.dataPtr dst.val).toNat + (b.acct dst).data.size ≤ (b.dataPtr src.val).toNat)
    (propFrame : ∀ x, ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x → mem' x = mem x)
    {k : Nat} (hk : k < (b.acct i).data.size)
    (hMain : k < 64 ∨ k = 108 ∨ 129 ≤ k ∨ i = dst ∧ 72 ≤ k ∧ k < 76) :
    mem' (b.dataPtr i.val + UInt64.ofNat k) = mem (b.dataPtr i.val + UInt64.ofNat k) :=
  propFrame _ fun hm => by
    have hSzI : (b.acct i).data.size < 178 := hi.elim (fun h => h ▸ hSrcSz.2) (fun h => h ▸ hDstSz.2)
    have : (b.slotPtr i.val).toNat = (b.slotPtr src.val).toNat ∨
        (b.slotPtr i.val).toNat = (b.slotPtr dst.val).toNat :=
      hi.elim (fun h => Or.inl (h ▸ rfl)) (fun h => Or.inr (h ▸ rfl))
    have : k < 64 ∨ k = 108 ∨ 129 ≤ k ∨
        ((b.slotPtr i.val).toNat = (b.slotPtr dst.val).toNat ∧ 72 ≤ k ∧ k < 76) :=
      hMain.imp id (Or.imp id (Or.imp id fun ⟨he, h⟩ => ⟨he ▸ rfl, h⟩))
    have hDataSrc := (SlotPtrFacts.of b (nd src)).dataEq
    have hDataDst := (SlotPtrFacts.of b (nd dst)).dataEq
    rcases hm with hm | hm | hm | hm
    all_goals refine tokenDataByte_not_inSpan (nd i) (nd _) (by decide) (by omega) ?_ hm
    all_goals simp only []
    all_goals omega
/-- Committed caller readback of one Token-2022 token slot after the mirrored `transferChecked` CPI
    (`off = 104` is the source info, `off = 216` the destination), plus the callee frame outside the footprint. -/
private theorem token2022AccountReadback_of_mirrorPrep
    {dirty : List (Fin 7)} (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {a signersPtr : Ptr} {amount : UInt64} {s0 sA post : SvmState}
    (p : MirrorTransferPrep (token := (6 : Fin 7)) b src dst mint auth a signersPtr amount hCpi s0 sA post)
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    {off : UInt64} (hi : i = src ∧ off = 104 ∨ i = dst ∧ off = 216)
    (hNSelf : Token2022Cpi.selfTransfer p.sPrep.mem
      (tcInfo sA (p.buf + 104) (b.slotPtr src.val))
      (tcInfo sA (p.buf + 216) (b.slotPtr dst.val)) = false)
    (hLenS : (tcInfo sA (p.buf + 104) (b.slotPtr src.val)).dataLen = UInt64.ofNat (b.acct src).data.size)
    (hLenD : (tcInfo sA (p.buf + 216) (b.slotPtr dst.val)).dataLen = UInt64.ofNat (b.acct dst).data.size)
    (hSrcSz : 165 ≤ (b.acct src).data.size ∧ (b.acct src).data.size < 178)
    (hDstSz : 165 ≤ (b.acct dst).data.size ∧ (b.acct dst).data.size < 178)
    (ownerOf : (b.acct i).owner = splToken2022ProgId)
    (mintOf : (b.acct i).splMint = b.key mint) (writable : metaIsWritable metas (b.key i) = true)
    (live : (b.acct i).lamports ≠ 0)
    (hClean : ∀ x : Ptr, inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x →
      s0.mem x = b.sPre.mem x) :
    Token2022AccountReadback b i mint p.sPrep.mem p.proposedMem
      (tcInfo sA (p.buf + off) (b.slotPtr i.val)) post ∧
    (i = dst → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
      a'.splDelegateOpt = (b.acct i).splDelegateOpt) ∧
    ∀ x, ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x →
      p.proposedMem x = p.sPrep.mem x := by
  have sz : 165 ≤ (b.acct i).data.size ∧ (b.acct i).data.size < 178 :=
    hi.elim (fun ⟨h, _⟩ => h ▸ hSrcSz) (fun ⟨h, _⟩ => h ▸ hDstSz)
  have hdr := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  obtain ⟨si, mi, di, ai, infos, checks, _, _, _, patchFrame, metadata, _⟩ :=
    token2022_transferChecked_effect p.h22 p.hop (cpiPolicyAgaveToken2022_agree hp _ _ _ p.h22 p.hHandCall)
  simp only [p.hInvInfos, List.cons.injEq, and_true] at infos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
  have hLenDNat : (tcInfo sA (p.buf + 216) (b.slotPtr dst.val)).dataLen.toNat = (b.acct dst).data.size := by
    rw [hLenD, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hNoDst := transferFeeAmountOffOpt_none_of_len_lt_178 p.sPrep.mem (hLenDNat ▸ hDstSz.2)
  simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at checks
  obtain ⟨_, _, _, _, _, _, _, w0, w2, _, ownS, ownD, _, _, stS, stD, _, _, _, _, _, _, _, _, _, geom, -⟩ := checks
  have separated : (b.dataPtr src.val).toNat + (b.acct src).data.size ≤ (b.dataPtr dst.val).toNat ∨
      (b.dataPtr dst.val).toNat + (b.acct dst).data.size ≤ (b.dataPtr src.val).toNat := by
    have hAp := geom.2.2.2.2
    rw [hNSelf] at hAp
    simp only [Bool.false_eq_true, ↓reduceIte, Token2022Cpi.apart] at hAp
    have hLenSNat : (tcInfo sA (p.buf + 104) (b.slotPtr src.val)).dataLen.toNat = (b.acct src).data.size := by
      rw [hLenS, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hLenSNat, hLenDNat] at hAp
    exact hAp
  have ⟨member, wr, own, len, st⟩ : tcInfo sA (p.buf + off) (b.slotPtr i.val) ∈ p.inv.infos ∧
      cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA (p.buf + off) (b.slotPtr i.val)) = true ∧
      memEq32 p.sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) p.inv.progKeyPtr = true ∧
      (tcInfo sA (p.buf + off) (b.slotPtr i.val)).dataLen = UInt64.ofNat (b.acct i).data.size ∧
      p.sPrep.mem (b.dataPtr i.val + 108) = 1 := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p.hInvInfos ▸ .head _, cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0, ownS, hLenS, stS⟩
    · exact ⟨p.hInvInfos ▸ .tail _ (.tail _ (.head _)),
        cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w2, ownD, hLenD, stD⟩
  obtain ⟨_, active⟩ := p.activeOf nd pre (i := i) (off := off) member wr
  have sfI := SlotPtrFacts.of b (nd i)
  obtain ⟨hLo, hHi, _, hOwn, hLam, _, hLenP, hData, -⟩ := SlotPtrFacts.of b (nd i)
  have preBytes (k : Nat) (hk : k < (b.acct i).data.size) :
      byteArrayRead (b.acct i).data k = p.sPrep.mem (b.dataPtr i.val + UInt64.ofNat k) :=
    have kp : (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat k).toNat = (b.slotPtr i.val).toNat + 88 + k :=
      sfI.dataAdd (k := k) (by omega)
    ((ConstructiveChainAuto.slotFacts b i.isLt (nd i)).data k hk).symm.trans
      ((p.hPrepAbv _ (by omega)).trans (hClean _ ⟨by
        change (b.slotPtr i.val + ABI.accDataLenOffset).toNat ≤ _
        omega, by
        change _ < (b.slotPtr i.val + ABI.accDataLenOffset).toNat + _
        omega⟩)).symm
  have propFrame (x : Ptr) (hx : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x) :
      p.proposedMem x = p.sPrep.mem x := patchFrame x fun _ m hIn => hx (transferPatches_in_footprint hNoDst m hIn)
  have md := metadata _ member
  have keep {x : Ptr} (low : ACC_MEM_LO.toNat ≤ x.toNat) (hm : p.proposedMem x = p.sPrep.mem x) :
      post.mem x = s0.mem x := by
    rw [p.hMemPost x, hm, ite_self]
    exact p.hPrepAbv x low
  have addr : b.slotPtr i.val + ABI.accLamportsOffset + 8 = b.slotPtr i.val + ABI.accDataLenOffset :=
    UInt64.add_assoc ..
  have valid : SpanValid (b.dataPtr i.val) 165 :=
    ⟨Nat.le_trans (by decide) (Nat.le_trans hLo (by omega)), by
      change (b.dataPtr i.val).toNat + 165 < 2 ^ 64
      omega⟩
  have protectedData {x : Ptr} (hdrX : inSpan (b.slotPtr i.val) 88 x)
      (j : Fin 7) (o n : Nat) (fits : o + n ≤ 165) :
      ¬ inSpan (b.dataPtr j.val + UInt64.ofNat o) (UInt64.ofNat n) x := by
    intro hit
    have addrJ := (SlotPtrFacts.of b (nd j)).dataAdd (k := o) (by omega)
    have base := (SlotPtrFacts.of b (nd j)).dataEq
    have sizeN : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    apply AccountHeaderTactic.bundle_hdr_not_inDirtyDataSlots (dirty := [j.val]) b (nd i) x hdrX
    refine ⟨j, .head _, nd j, ?_⟩
    have inc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    unfold inSpan at hit
    unfold inSpanNat
    omega
  have lam : post.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) = (b.acct i).lamports := by
    have : (8 : UInt64).toNat = 8 ∧ (88 : UInt64).toNat = 88 := ⟨rfl, rfl⟩
    refine Eq.trans (readU64_eq_of_memEqRange (by omega) ?_) (b.slot_info (nd i)).2.2.2.2.2.1
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hd : inSpan (b.slotPtr i.val) 88 x := ⟨by omega, by omega⟩
    refine (keep (Nat.le_trans hLo hd.1) (propFrame x ?_)).trans
      (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i) x hd).symm
    exact not_or.mpr ⟨protectedData hd src 64 8 (by decide), not_or.mpr ⟨protectedData hd dst 64 8 (by decide),
      not_or.mpr ⟨protectedData hd src 72 36 (by decide), protectedData hd src 121 8 (by decide)⟩⟩⟩
  have hSzNat : (UInt64.ofNat (b.acct i).data.size).toNat = (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have rd := TxCommitFrame.readback_of_fields ⟨nd i, writable⟩ (lam ▸ live)
    ((readPubkey_eq_of_memEqRange (by omega) fun x (hx : inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x) =>
      keep (Nat.le_trans hLo (Nat.le_trans (by omega) hx.1)) (md.1 x hx)).trans hdr.2.1)
    ((congrArg UInt64.toNat ((readU64_eq_of_memEqRange (by omega) fun x hx => keep
      (Nat.le_trans hLo (Nat.le_trans (by omega) hx.1)) (md.2.2 x (addr.symm ▸ hx))).trans
        hdr.2.2.1)).trans hSzNat)
  let account := (commitTx c metas signers post).acctOrEmpty (b.key i)
  have bytes (k : Nat) (hk : k < (b.acct i).data.size) :
      byteArrayRead account.data k = p.proposedMem (b.dataPtr i.val + UInt64.ofNat k) := by
    have hkPtr := sfI.dataAdd (k := k) (by omega)
    have hLenRaw : sA.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size := len
    have hLenRawNat : (sA.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size := by
      rw [hLenRaw, hSzNat]
    have hNWLen : (sA.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 := by
      have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
      omega
    have hLenMax : sA.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
      have : MAX_ACCOUNT_DATA_LEN.toNat = 10485760 := rfl
      exact UInt64.le_iff_toNat_le.mpr (by omega)
    have hInData : b.dataPtr i.val + UInt64.ofNat k - AccountView.dataPtr (b.slotPtr i.val) <
        sA.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) := by
      have hkPtr' : (AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat k).toNat =
          (b.slotPtr i.val).toNat + 88 + k := hkPtr
      have hData' : (AccountView.dataPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 88 := hData
      change AccountView.dataPtr (b.slotPtr i.val) + UInt64.ofNat k - AccountView.dataPtr (b.slotPtr i.val) < _
      rw [hLenRaw, UInt64.lt_iff_toNat_lt, u64_sub_toNat_noWrap (by omega), hSzNat]
      omega
    have hw := cpiAddrWritable_mono_mode p.sPrep.mem p.proposedMem p.inv
      (b.dataPtr i.val + UInt64.ofNat k) (cpiModeOf p.sPrep p.inv)
      (cpiAddrWritable_of_owned_data p.sPrep.mem p.proposedMem p.inv _ _
        active wr own hNWLen hLenMax hInData)
    rw [rd.data_eq, byteArrayRead_readByteArray _ _ _ _ (by omega), p.hMemPost _, hw]
    rfl
  have hMainSafe (k : Nat) (hk : k < (b.acct i).data.size)
      (hMain : k < 64 ∨ k = 108 ∨ 129 ≤ k ∨ i = dst ∧ 72 ≤ k ∧ k < 76) :
      p.proposedMem (b.dataPtr i.val + UInt64.ofNat k) = p.sPrep.mem (b.dataPtr i.val + UInt64.ofNat k) :=
    mirrorPrep_mainByte_safe nd (hi.imp And.left And.left) hSrcSz hDstSz separated propFrame hk hMain
  have fieldPrefix (k : Nat) (hk : k < 64) :=
    (bytes k (by omega)).trans ((hMainSafe k (by omega) (Or.inl hk)).trans (preBytes k (by omega)).symm)
  have closeAuthKept : account.splCloseAuthOpt = (b.acct i).splCloseAuthOpt :=
    byteArrayReadU32_eq_of_bytes fun k hk => (bytes (129 + k) (by omega)).trans
      ((hMainSafe (129 + k) (by omega) (Or.inr (Or.inr (Or.inl (by omega))))).trans
        (preBytes _ (by omega)).symm)
  have tlvKept : ∀ k : Nat, 165 ≤ k → k < (b.acct i).data.size →
      byteArrayRead account.data k = byteArrayRead (b.acct i).data k := fun k hk hlt =>
    (bytes k hlt).trans ((hMainSafe k hlt (Or.inr (Or.inr (Or.inl (by omega))))).trans (preBytes k hlt).symm)
  have destinationDelegate (eq : i = dst) : account.splDelegateOpt = (b.acct i).splDelegateOpt :=
    byteArrayReadU32_eq_of_bytes fun k hk => (bytes (72 + k) (by omega)).trans
      ((hMainSafe (72 + k) (by omega) (Or.inr (Or.inr (Or.inr ⟨eq, by omega, by omega⟩)))).trans
        (preBytes _ (by omega)).symm)
  have h165 : (165 : UInt64).toNat = 165 := rfl
  have delegateZero (zero : (b.acct i).splDelegateOpt = 0) : account.splDelegateOpt = 0 := by
    rcases hi with ⟨rfl, -⟩ | ⟨ht, -⟩
    · have preZero : memReadU32 p.sPrep.mem (b.dataPtr i.val + 72) = 0 := (memReadU32_eq_readU32 p.sPrep _).trans
        ((rb_u32_of_mem (s := p.sPrep) (sz := 165) (off := 72)
          (fun k hk => preBytes k (by omega)) valid (by decide)).symm.trans zero)
      have notDelegated : Token2022Cpi.delegated p.sPrep.mem (tcInfo sA (p.buf + 104) (b.slotPtr i.val))
          (tcInfo sA (p.buf + 160) (b.slotPtr mint.val)) (tcInfo sA (p.buf + 272) (b.slotPtr auth.val)) = false := by
        change (_ && memReadU32 p.sPrep.mem (b.dataPtr i.val + 72) == 1 && _) = false
        rw [preZero, show ((0 : UInt32) == 1) = false from rfl, Bool.and_false, Bool.false_and]
      refine (byteArrayReadU32_eq_of_bytes fun k hk => (bytes (72 + k) (by omega)).trans
        ((patchFrame _ fun q m => ?_).trans (preBytes (72 + k) (by omega)).symm)).trans zero
      unfold Token2022Cpi.transferPatches at m
      rw [hNSelf] at m
      dsimp only at m
      rw [hNoDst] at m
      simp only [Token2022Cpi.wordPatch, notDelegated, Bool.false_eq_true, ↓reduceIte, ite_self,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at m
      have := (SlotPtrFacts.of b (nd dst)).dataEq
      rcases m with rfl | rfl
      · exact tokenDataByte_not_inSpan (nd i) (nd i) (offw := 64) (lenw := 8) (by decide) (by omega) (by omega)
      · exact tokenDataByte_not_inSpan (nd i) (nd dst) (offw := 64) (lenw := 8) (by decide) (by omega) (by omega)
    · exact (destinationDelegate ht).trans zero
  exact ⟨⟨sz, ownerOf, mintOf, (memReadU64_eq_readU64 p.sPrep _).trans
      (rb_u64_of_mem (s := p.sPrep) (sz := 165) (off := 64)
        (fun k hk => preBytes k (by omega)) valid (by decide)).symm,
    ⟨account, rd.lookup, rd.owner_eq, rd.data_size_eq,
      (byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)).trans mintOf,
      byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (32 + k) (by omega),
      (by
        rw [ChainAcct.splState, bytes 108 (by omega), hMainSafe 108 (by omega) (Or.inr (Or.inl rfl))]
        exact st),
      delegateZero,
      (rb_u64_of_mem (s := { mem := p.proposedMem }) (sz := 165) (off := 64)
        (fun k hk => bytes k (by omega)) valid (by decide)).trans
        (memReadU64_eq_readU64 { mem := p.proposedMem } _).symm,
      byteArrayReadU32_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega), closeAuthKept, tlvKept⟩⟩,
    fun eq a' found => Option.some.inj (found.symm.trans rd.lookup) ▸ destinationDelegate eq, propFrame⟩
section
variable (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (hSrcDst : src ≠ dst)
    (hTok : b.key 6 = splToken2022ProgId)
    (srcSize : 165 ≤ (b.acct src).data.size ∧ (b.acct src).data.size < 178)
    (dstSize : 165 ≤ (b.acct dst).data.size ∧ (b.acct dst).data.size < 178)
    (srcOwner : (b.acct src).owner = splToken2022ProgId) (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true) (dstWrite : metaIsWritable metas (b.key dst) = true)
    (srcLive : (b.acct src).lamports ≠ 0) (dstLive : (b.acct dst).lamports ≠ 0)
include hp nd hsrcN hdstN hSrcDst hTok srcSize dstSize srcOwner dstOwner srcMint dstMint
  srcWrite dstWrite srcLive dstLive
private noncomputable def token2022TransferRun_of_mirror
    {a signersPtr : Ptr} {amount : UInt64} {dec : UInt8} {s0 sA post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId) (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hExec : mirrorExecTransferChecked (b.slotPtr 6) a amount dec signersPtr sA = .ok () post) :
    Token2022TransferRun b src dst mint amount hCpi post := by
  apply Classical.choice
  as_aux_lemma =>
    have p := mirrorExecTransferChecked_prep (token := (6 : Fin 7)) b nd hHand0 hAH hAC hAPriv hASp hALo hAHi
      hAbvA hA0 hA1 hA2 hA3
      ((b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd 6))).1.trans hTok) hExec
    have hCl (i : Fin 7) (hi : i = src ∨ i = dst) (x : Ptr)
        (hx : inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) :
        s0.mem x = b.sPre.mem x :=
      dirty01_preserves_tokSlot b nd (hi.elim (· ▸ hsrcN) (· ▸ hdstN)) pre (by decide) x (Or.inr hx)
    have hLenOf (j : Fin 7) (o : UInt64) :
        (tcInfo sA (p.buf + o) (b.slotPtr j.val)).dataLen = UInt64.ofNat (b.acct j).data.size := by
      obtain ⟨hLo, hHi, _, _, _, _, hLenP, _, -⟩ := SlotPtrFacts.of b (nd j)
      have hdrJ := b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd j))
      change sA.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct j).data.size
      have hEq : sA.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) =
          s0.readU64 (b.slotPtr j.val + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by omega)
          fun x hx => hAbvA x (Nat.le_trans hLo (Nat.le_trans (by omega) hx.1))
      exact hEq.trans hdrJ.2.2.1
    have hLenS := hLenOf src 104
    have hLenD := hLenOf dst 216
    have hLenDLt : (tcInfo sA (p.buf + 216) (b.slotPtr dst.val)).dataLen.toNat < 178 := by
      rw [hLenD, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact dstSize.2
    have hNSelf : Token2022Cpi.selfTransfer p.sPrep.mem
        (tcInfo sA (p.buf + 104) (b.slotPtr src.val))
        (tcInfo sA (p.buf + 216) (b.slotPtr dst.val)) = false := by
      have hKeyOf (j : Fin 7) : readPubkey p.sPrep (AccountView.keyPtr (b.slotPtr j.val)) = b.key j := by
        obtain ⟨hLo, hHi, hKeyP, _, _, _, _, _, -⟩ := SlotPtrFacts.of b (nd j)
        have hdrJ := b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd j))
        exact (readPubkey_eq_of_memEqRange (by omega)
          fun x hx => p.hPrepAbv x (Nat.le_trans hLo (Nat.le_trans (by omega) hx.1))).trans hdrJ.1
      change memEq32 p.sPrep.mem (AccountView.keyPtr (b.slotPtr src.val))
        (AccountView.keyPtr (b.slotPtr dst.val)) = false
      cases hEq : memEq32 p.sPrep.mem (AccountView.keyPtr (b.slotPtr src.val))
          (AccountView.keyPtr (b.slotPtr dst.val)) with
      | false => rfl
      | true =>
        exfalso
        have hPkEq : readPubkey p.sPrep (AccountView.keyPtr (b.slotPtr src.val)) =
            readPubkey p.sPrep (AccountView.keyPtr (b.slotPtr dst.val)) :=
          (memEq32_iff_readPubkey p.sPrep _ _).mp hEq
        have hDistinct : b.key src ≠ b.key dst :=
          txAccSpecs_nonDup_key_ne c metas signers
            (Nat.lt_of_lt_of_le src.isLt b.hLen) (Nat.lt_of_lt_of_le dst.isLt b.hLen)
            (Fin.val_ne_of_ne hSrcDst) (b.hNonDup src (nd src)) (b.hNonDup dst (nd dst))
        exact hDistinct ((hKeyOf src).symm.trans (hPkEq.trans (hKeyOf dst)))
    have srcRb := token2022AccountReadback_of_mirrorPrep hp b nd p pre (Or.inl ⟨rfl, rfl⟩)
      hNSelf hLenS hLenD srcSize dstSize srcOwner srcMint srcWrite srcLive (hCl src (Or.inl rfl))
    have dstRb := token2022AccountReadback_of_mirrorPrep hp b nd p pre (Or.inr ⟨rfl, rfl⟩)
      hNSelf hLenS hLenD srcSize dstSize dstOwner dstMint dstWrite dstLive (hCl dst (Or.inr rfl))
    refine ⟨⟨p.sPrep, post, p.buf, p.buf + 104, 4, signersPtr, if signersPtr == 0 then 0 else 1,
      p.inv, p.proposedMem, _, _, _, _, p.hPrepHand, p.hInvEq, p.hSys, p.hInvInfos, p.h22, p.hop, p.hamount,
      p.hHandCall, srcRb.1, dstRb.1, hNSelf, hLenDLt, dstRb.2.1 rfl, fun x hx hn => ?_⟩⟩
    rw [p.hMemPost x, srcRb.2.2 x fun h => hn (Or.inr h), ite_self]
    exact (p.hPrepAbv x hx).trans (pre x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx),
      fun h => hn (Or.inl h)⟩))
/-- Compose the actual helper execution with exact Token-2022 committed accounting. -/
theorem tokenTransferChecked_token2022_commit
    {amount : UInt64} {dec : UInt8} {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1])) (hHand0 : s0.cpiHandler = hCpi)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  obtain ⟨_, _, _, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, hA0, hA1, hA2, hA3, hExec⟩ :=
    unsigned_prep_sA (token := (6 : Fin 7)) b hSpLo hSpHi run
  exact transferChecked_token2022_commit hp b src dst mint amount post
    (token2022TransferRun_of_mirror hp b nd hsrcN hdstN hSrcDst hTok srcSize dstSize srcOwner dstOwner
      srcMint dstMint srcWrite dstWrite srcLive dstLive pre hHand0 hAH hAC hAPriv hASp hALo hAHi hAbvA
      hA0 hA1 hA2 hA3 hExec)
/-- Compose the actual helper execution with exact Token-2022 committed accounting. -/
theorem tokenTransferCheckedSigned_token2022_commit
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1])) (hHand0 : s0.cpiHandler = hCpi)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  obtain ⟨_, _, _, hALo, hAHi, hAH, hAC, hAPriv, _, hASp, hAbvA, hA0, hA1, hA2, hA3, _, hExec⟩ :=
    signed_prep_sA (token := (6 : Fin 7)) b hSpLo hSpHi run
  exact transferChecked_token2022_commit hp b src dst mint amount post
    (token2022TransferRun_of_mirror hp b nd hsrcN hdstN hSrcDst hTok srcSize dstSize srcOwner dstOwner
      srcMint dstMint srcWrite dstWrite srcLive dstLive pre hHand0 hAH hAC hAPriv hASp hALo hAHi hAbvA
      hA0 hA1 hA2 hA3 hExec)
end
end Percolator.Verify.AbstractToken2022VaultCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultCpi."
