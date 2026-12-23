import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.Hygiene

/-!
# Constructive Op 5 (`InitPortfolio`) at `AccountDb` Level (Issue #158)

Proves `op5_initPortfolio_constructive`, returning exact post-state `PortfolioHeader`
(magic, dex, owner, zero capital/margins/flags), all 8 `zeroLeg` slots, and account frame.
-/

namespace Percolator.Verify.TypedResolveDebtWitnessPfl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLiveness
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit

def initPflMetasOf (dexKey pflKey ownerKey : Pubkey) : List TxAccMeta :=
  [⟨dexKey, false⟩, ⟨pflKey, true⟩, ⟨ownerKey, false⟩]

def initPflIxOf : ByteArray := ⟨#[IxOp.initPortfolio]⟩

abbrev zeroPflHdr : PortfolioHeader := PortfolioHeader.readBytes ByteArray.empty

theorem op5_initPortfolio_constructive (c : Chain) (pid dexKey pflKey ownerKey : Pubkey)
    (d f : ChainAcct) (distinct : [dexKey, pflKey, ownerKey].Nodup)
    (hd : c.accts dexKey = some d) (hf : c.accts pflKey = some f)
    (downer : d.owner = pid) (fowner : f.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (fsize : f.data.size = portfolioLayout.totalSize.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX)
    (fresh : byteArrayReadU32 f.data 0 = 0) (funded : f.lamports ≠ 0)
    (bounds : AgaveTxBounds c (initPflMetasOf dexKey pflKey ownerKey) [ownerKey] initPflIxOf) :
    let metas := initPflMetasOf dexKey pflKey ownerKey
    ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas [ownerKey] initPflIxOf pid) = .ok () t ∧
      let post := commitTx c metas [ownerKey] t
      (∃ f', post.accts pflKey = some f' ∧ f'.owner = pid ∧
        f'.data.size = portfolioLayout.totalSize.toNat ∧
        PortfolioHeader.readBytes f'.data =
          { zeroPflHdr with magic := MAGIC_PORTFOLIO, dex := dexKey, owner := ownerKey } ∧
        (∀ j, j < 8 → portfolioLayout.readSlotBytes f'.data j = zeroLeg)) ∧
      ∀ k, k ≠ pflKey → post.accts k = c.accts k := by
  dsimp only
  let metas := initPflMetasOf dexKey pflKey ownerKey
  let b : TxSlotBundle c metas [ownerKey] initPflIxOf pid 3 :=
    AgaveConstructiveStep.ofBounds bounds (by simpa [metas, initPflMetasOf] using! distinct)
  have nd (i : Fin 3) : b.nonDup i = true := rfl
  have a0 : b.acct 0 = d := slot_acct b hd
  have a1 : b.acct 1 = f := slot_acct b hf
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 1).data.size := a1 ▸ Nat.le_of_eq fsize.symm
  have wP : metaIsWritable metas (b.key 1) = true :=
    metaIsWritable_of_getElem metas (by decide : 1 < 3) rfl
  have hvf : SpanValid (b.dataPtr 1) portfolioLayout.totalSize := by
    simpa [fsize, a1] using (b.slot_spanValid (nd 1)).1
  have hvh : SpanValid (b.dataPtr 1) PortfolioHeader.size := hvf.mono (by decide)
  have hUnp : Lifecycle.InitPortfolioAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.ixSlice, b.progIdPtr) b.sPre := by
    have h3 := (fwd_unpack3 b PErr.aliasedAccounts (Nat.le_refl _) (fun _ _ => rfl)).run
    have hSig : checkSigner (b.slotPtr 2) Err.missingRequiredSignature b.sPre = .ok () b.sPre :=
      (requireSigner_ok_iff ..).mpr ⟨((slot_basic b (nd 2)).2.2.2.2.2.2.1).mpr (List.mem_singleton.mpr rfl), rfl⟩
    unfold Lifecycle.InitPortfolioAccs.unpack
    exact bind_step h3 (bind_step hSig rfl)
  have omD := owned_magic b (i := ⟨0, by decide⟩) (nd _) hd downer dsize (by decide) dmagic (err := PErr.invalidMagic)
  have omF := owned_fresh_funded b (i := ⟨1, by decide⟩) (nd _) hf fowner fsize (by decide) fresh
    funded
  have hPflSz : PflOff.size = portfolioLayout.totalSize := by decide
  obtain ⟨⟨⟩, s1, zc, -, -⟩ := fwd_zeroWords (b.dataPtr 1) 0 (PflOff.size >>> 3) b.sPre (hPflSz ▸ hvf.2)
  obtain ⟨w1, -, -, -, h8, h16, h32, h64, hKey⟩ :=
    zeroInit_all_zero_fields (b.dataPtr 1) PflOff.size (hPflSz ▸ hvf) (by decide) zc.run
  have zH : PortfolioHeader.read s1 (b.dataPtr 1) = zeroPflHdr := by
    unfold PortfolioHeader.read zeroPflHdr PortfolioHeader.readBytes
    simp (discharger := decide) only [h8, h32, h64, hKey]
    rfl
  have zL (j : Nat) (hj : j < 8) : Leg.read s1 (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) = zeroLeg := by
    have h104 : LegOff.size.toNat = 104 := rfl
    have h144 : PortfolioHeader.size.toNat = 144 := rfl
    have hOff : (PortfolioHeader.size + UInt64.ofNat j * LegOff.size).toNat = 144 + j * 104 := by
      have hj64 : j < 2 ^ 64 := Nat.lt_trans hj (by decide)
      have hMul : (UInt64.ofNat j * LegOff.size).toNat = j * 104 := by
        rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj64, h104,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) (by decide : 1000 ≤ 2 ^ 64))]
      rw [u64_add_toNat_noWrap (by omega), hMul, h144]
    have hLegEq : legPtrAt (b.dataPtr 1) (UInt64.ofNat j) =
        b.dataPtr 1 + (PortfolioHeader.size + UInt64.ofNat j * LegOff.size) := by
      unfold legPtrAt
      exact UInt64.add_assoc ..
    have hR8 (c : UInt64) (hc : c.toNat < 104) : s1.readU8 (legPtrAt (b.dataPtr 1) (UInt64.ofNat j) + c) = 0 := by
      rw [hLegEq, UInt64.add_assoc]
      exact h8 _ (by rw [u64_add_toNat_noWrap (by omega), hOff]
                     exact Nat.lt_of_lt_of_le (by omega) (by decide : 976 ≤ PflOff.size.toNat))
    have hR64 (c : UInt64) (hc : c.toNat + 8 ≤ 104) :
        s1.readU64 (legPtrAt (b.dataPtr 1) (UInt64.ofNat j) + c) = 0 := by
      rw [hLegEq, UInt64.add_assoc]
      exact h64 _ (by rw [u64_add_toNat_noWrap (by omega), hOff]
                      exact Nat.le_trans (by omega) (by decide : 976 ≤ PflOff.size.toNat))
    have hRPk (c : UInt64) (hc : c.toNat + 32 ≤ 104) :
        readPubkey s1 (legPtrAt (b.dataPtr 1) (UInt64.ofNat j) + c) = Pubkey.zero := by
      rw [hLegEq, UInt64.add_assoc]
      exact hKey _ (by rw [u64_add_toNat_noWrap (by omega), hOff]
                       exact Nat.le_trans (by omega) (by decide : 976 ≤ PflOff.size.toNat))
    unfold Leg.read zeroLeg
    simp (discharger := decide) only [hR8, hR64, hRPk]
  let s2 := s1.writeU32 (b.dataPtr 1 + PortfolioHeader.magicOff) MAGIC_PORTFOLIO
  obtain ⟨rH2, w2⟩ := PortfolioHeader.read_after_set_magic (b.dataPtr 1) MAGIC_PORTFOLIO s1 s2 hvh rfl
  have f1 : MemStackOr b.sPre s1 (inSpan (b.dataPtr 1) portfolioLayout.totalSize) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      dsimp only [inFieldSpan] at hx
      rw [u64_add_0] at hx
      rwa [← hPflSz]) w1
  have f2 : MemStackOr s1 s2 (inSpan (b.dataPtr 1) PortfolioHeader.size) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact hvh.inSpan_sub (by decide) hx) w2
  have hdrInPfl : ∀ x, inSpan (b.dataPtr 1) PortfolioHeader.size x →
      inSpan (b.dataPtr 1) portfolioLayout.totalSize x := fun x hx =>
    hvf.inSpan_sub (off := 0) (w := PortfolioHeader.size) (by decide) (by
      rw [u64_add_0]
      exact hx)
  have toDirty {S : SvmState} (fS : MemStackOr b.sPre S (inSpan (b.dataPtr 1) portfolioLayout.totalSize)) :
      MemStackOr b.sPre S (b.inDirtyDataSlots [1]) :=
    fS.weaken fun _ hx => WireAuto.in_dirtyData_base (dirty := [1]) (i := 1) (by decide) (nd 1)
      (Nat.le_trans fs (Nat.le_add_right ..)) hx
  have keyAt {S : SvmState} (fS : MemStackOr b.sPre S (inSpan (b.dataPtr 1) portfolioLayout.totalSize))
      (i : Fin 3) : readPubkey S (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    (b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots (toDirty fS) (nd i))).1
  have c0 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (nd _) (nd _)
    (off := PortfolioHeader.dexOff) (Nat.le_trans (by decide) fs)
  obtain ⟨s3, hCopyD⟩ : ∃ s3,
      PortfolioHeader.copy_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0)) s2 = .ok () s3 := ⟨_, rfl⟩
  obtain ⟨rH3, w3⟩ := PortfolioHeader.read_after_copy_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0))
    s2 s3 hvh c0.1 c0.2 hCopyD
  have f3 : MemStackOr s2 s3 (inSpan (b.dataPtr 1) PortfolioHeader.size) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact hvh.inSpan_sub (by decide) hx) w3
  have f12 : MemStackOr b.sPre s2 (inSpan (b.dataPtr 1) portfolioLayout.totalSize) :=
    f1.trans_same (f2.weaken hdrInPfl)
  have f13 : MemStackOr b.sPre s3 (inSpan (b.dataPtr 1) portfolioLayout.totalSize) :=
    f12.trans_same (f3.weaken hdrInPfl)
  have c2 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨2, by decide⟩) (nd _) (nd _)
    (off := PortfolioHeader.ownerOff) (Nat.le_trans (by decide) fs)
  obtain ⟨t, hCopyO⟩ : ∃ t, PortfolioHeader.copy_owner (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 2)) s3 = .ok () t :=
    ⟨_, rfl⟩
  obtain ⟨rH4, w4⟩ := PortfolioHeader.read_after_copy_owner (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 2))
    s3 t hvh c2.1 c2.2 hCopyO
  have f4 : MemStackOr s3 t (inSpan (b.dataPtr 1) PortfolioHeader.size) :=
    MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
      cases List.mem_singleton.mp hg
      exact hvh.inSpan_sub (by decide) hx) w4
  have fHdr : MemStackOr s1 t (inSpan (b.dataPtr 1) PortfolioHeader.size) := (f2.trans_same f3).trans_same f4
  have fAll : MemStackOr b.sPre t (inSpan (b.dataPtr 1) portfolioLayout.totalSize) :=
    f1.trans_same (fHdr.weaken hdrInPfl)
  have hHt : PortfolioHeader.read t (b.dataPtr 1) =
      { zeroPflHdr with magic := MAGIC_PORTFOLIO, dex := dexKey, owner := ownerKey } := by
    have hk0 : readPubkey s2 (AccountView.keyPtr (b.slotPtr 0)) = dexKey := keyAt f12 ⟨0, by decide⟩
    have hk2 : readPubkey s3 (AccountView.keyPtr (b.slotPtr 2)) = ownerKey := keyAt f13 ⟨2, by decide⟩
    rw [rH4, rH3, rH2, zH, hk0, hk2]
  have hLt (j : Nat) (hj : j < 8) : Leg.read t (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) = zeroLeg := by
    have hj64 : j < 2 ^ 64 := Nat.lt_trans hj (by decide)
    have h104 : LegOff.size.toNat = 104 := rfl
    have h144 : PortfolioHeader.size.toNat = 144 := rfl
    have hTot : portfolioLayout.totalSize.toNat = 976 := rfl
    have hLegEq : Leg.size = LegOff.size := rfl
    have hOff : (PortfolioHeader.size + UInt64.ofNat j * LegOff.size).toNat = 144 + j * 104 := by
      have hMul : (UInt64.ofNat j * LegOff.size).toNat = j * 104 := by
        rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj64, h104,
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega) (by decide : 1000 ≤ 2 ^ 64))]
      rw [u64_add_toNat_noWrap (by omega), hMul, h144]
    have hPtrNat : (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)).toNat = (b.dataPtr 1).toNat + 144 + j * 104 := by
      unfold legPtrAt slotAddr
      rw [hLegEq, UInt64.add_assoc, u64_add_toNat_noWrap (by have := hvf.2
                                                             rw [hOff]
                                                             omega), hOff]
      omega
    have hLegDisj : spansDisjoint (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) Leg.size
        (b.dataPtr 1) PortfolioHeader.size := by
      unfold spansDisjoint
      rw [hPtrNat, h144]
      omega
    have hLegSp : SpanValid (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) Leg.size := by
      refine ⟨?_, ?_⟩
      · have := hvf.1
        rw [hPtrNat]
        omega
      · rw [hPtrNat, hLegEq, h104]
        have := hvf.2
        omega
    exact (Leg.read_eq_of_memStackOr hLegSp fHdr fun _ hx hy =>
      not_inSpan_of_spansDisjoint hLegDisj hy hx).trans (zL j hj)
  have hRun : Core.SimpleOps.handleInitPortfolio ACC_MEM_LO b.sPre = .ok () t := by
    have hSetM : PortfolioHeader.set_magic (b.dataPtr 1) MAGIC_PORTFOLIO s1 = .ok () s2 := rfl
    have hW1 := writable b (i := ⟨1, by decide⟩) (nd _) wP
    unfold Core.SimpleOps.handleInitPortfolio
    exact bind_step hUnp (bind_step omD (bind_step (bind_step hW1 omF)
      (bind_step zc.run (bind_step hSetM (bind_step hCopyD hCopyO)))))
  have hDisp : Core.dispatch ACC_MEM_LO b.sPre = .ok () t := by
    rw [TxSlotBundle.sPre, route_serialized bounds (by decide : 0 < initPflIxOf.size)]
    exact hRun
  have hDirty := toDirty fAll
  have hw : ∀ i ∈ ([1] : List (Fin 3)), WritableSlot b i := fun i hi => by
    simp only [List.mem_singleton] at hi
    subst hi
    exact ⟨rfl, wP⟩
  have hCover := commitCoverage_of_writable_present (b := b) (dirty := [1]) fun k hk => by
    simp only [metas, initPflMetasOf, metaIsWritable, List.any_cons, List.any_nil, Bool.or_false,
      Bool.false_or, Bool.and_true, Bool.and_false, beq_iff_eq] at hk
    subst hk
    simp [hf]
  have post := commit_dirty_and_clean rfl hDirty hw hCover [] (by simp)
  refine ⟨t, hDisp,
    ⟨_, post.present 1 (by decide), (post.owner 1 (by decide)).trans ((congrArg ChainAcct.owner a1).trans fowner),
     (post.dataLen 1 (by decide)).trans ((congrArg (fun a => a.data.size) a1).trans fsize),
     (post.readStruct 1 (by decide) (svm_codec PortfolioHeader) (Nat.le_trans (by decide) fs)).trans hHt,
     fun j hj => by
       have hRb := TypedArrayAuto.StructArrayLens.slotReadback_codec (L := legLayout) portfolioLayout.elem
         (post.readback 1 (by decide)) fs (by decide) hj
       exact hRb.symm.trans (hLt j hj)⟩,
    fun k hk => post.clean k (show k ∉ [pflKey] by simp [hk])⟩

#print axioms op5_initPortfolio_constructive

end Percolator.Verify.TypedResolveDebtWitnessPfl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessPfl."
