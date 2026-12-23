import Percolator.Verify.TypedWindDownTrace
import LeanSVM.Verify.Hygiene
/-! # Constructive Op 1 (`CreateMarket` with `maxFrontBps`) (Issue #158) -/
namespace Percolator.Verify.TypedResolveDebtWitnessMktPfl
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ChainLiveness LeanSVM.Math
open Percolator Percolator.TypedAccounts Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
private theorem mw {mp : Ptr} {s0 s s' : SvmState} {R : Market} {off w : UInt64} (g : Market → Market)
    (I : Market.read s mp = R ∧ MemStackOr s0 s (inSpan mp Market.size)) (hv : SpanValid mp Market.size)
    (fit : off.toNat + w.toNat ≤ Market.size.toNat)
    (h : Market.read s' mp = g (Market.read s mp) ∧ StructMemWrites mp [⟨off, w⟩] s s') :
    Market.read s' mp = g R ∧ MemStackOr s0 s' (inSpan mp Market.size) :=
  ⟨I.1 ▸ h.1, I.2.trans_same (MemStackOr.weaken (fun _ ⟨_, hg, hx⟩ => by
    cases List.mem_singleton.mp hg
    exact hv.inSpan_sub fit hx) h.2)⟩

private theorem mclock {mp : Ptr} {s0 s s' : SvmState} {R : Market}
    (I : Market.read s mp = R ∧ MemStackOr s0 s (inSpan mp Market.size)) (hv : SpanValid mp Market.size)
    (hsp : s.stackSp = s'.stackSp) (room : StackRoom s' 48) (al : s'.stackSp.toNat % 8 = 0) {sl : UInt64}
    (hsl : s.slot = sl) : ∃ t, Core.Kernels.getClockSlot s = .ok sl t ∧
      Market.read t mp = R ∧ MemStackOr s0 t (inSpan mp Market.size) := by
  obtain ⟨t, hClk, -, -, -, -, -, -, -, hMem⟩ := op7_clock s (hsp ▸ room.1) (hsp ▸ room.2) (hsp ▸ al)
  have hFr : MemStackOr s t (fun _ => False) := fun x hx =>
    hMem x (Nat.le_of_not_gt fun h => hx (Or.inl h))
  exact ⟨t, hsl ▸ hClk, (Market.read_eq_of_memStackOr hv hFr fun _ _ h => h).trans I.1,
    I.2.trans_same (hFr.weaken fun _ h => h.elim)⟩

private theorem loadU16_ix {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} (b : TxSlotBundle c metas sg ix pid n)
    (off : Nat) (hFit : off + 2 ≤ ix.size) :
    loadU16 b.ixSlice.ptr (UInt64.ofNat off) b.sPre = .ok (byteArrayReadU16 ix off) b.sPre := by
  refine (loadU16_ok_iff ..).mpr ⟨Eq.symm ?_, rfl⟩
  have h0 : b.sPre.mem (b.ixSlice.ptr + UInt64.ofNat off) = byteArrayRead ix off :=
    ChainLiveness.serializeTx_ix_readU8 c metas sg ix pid b.hB off (by omega)
  have h1 : b.sPre.mem (b.ixSlice.ptr + UInt64.ofNat off + 1) = byteArrayRead ix (off + 1) := by
    have h := ChainLiveness.serializeTx_ix_readU8 c metas sg ix pid b.hB (off + 1) (by omega)
    have hp : b.ixSlice.ptr + UInt64.ofNat off + 1 =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat (off + 1) := by
      rw [show b.ixSlice.ptr = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 from rfl,
        UInt64.add_assoc, UInt64.ofNat_add]
      rfl
    rwa [← hp] at h
  unfold SvmState.readU16 byteArrayReadU16
  rw [h0, h1]

set_option hygiene false in
local macro "mset " f:ident v:term:max : tactic => do
  let rd := Lean.mkIdent (`Market ++ Lean.Name.mkSimple ("read_after_set_" ++ f.getId.toString))
  `(tactic| have I := mw (fun r => {r with $f:ident := $v}) I hvm (by decide) ($rd _ $v _ _ hvm rfl))

theorem op2_createMarket_front_constructive
    (c : Chain) (pid dexKey mktKey mintKey oracleKey : Pubkey) (d m : ChainAcct)
    (distinct : [dexKey, mktKey, mintKey, oracleKey].Nodup)
    (hd : c.accts dexKey = some d) (hm : c.accts mktKey = some m)
    (downer : d.owner = pid) (mowner : m.owner = pid)
    (dsize : d.data.size = Dex.size.toNat) (msize : m.data.size = Market.size.toNat)
    (dmagic : (Dex.readBytes d.data).magic = MAGIC_DEX) (fresh : byteArrayReadU32 m.data 0 = 0) (funded : m.lamports ≠ 0)
    (quote : (Dex.readBytes d.data).quoteMint = mintKey)
    (room : (Dex.readBytes d.data).nextMarketId.toNat + 1 < 2 ^ 64)
    (ix : ByteArray) (isz : ix.size = 123) (op : byteArrayRead ix 0 = IxOp.createMarket)
    (initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm : UInt64)
    (maxFrontBps : UInt16) (hMf : maxFrontBps.toUInt64 ≤ BPS_DEN)
    (r1 : byteArrayReadU64 ix 1 = initPrice) (r9 : byteArrayReadU64 ix 9 = imBps)
    (r17 : byteArrayReadU64 ix 17 = mmBps) (r25 : byteArrayReadU64 ix 25 = liqFeeBps)
    (r33 : byteArrayReadU64 ix 33 = 0) (r41 : byteArrayReadU64 ix 41 = maxMoveBps)
    (r49 : byteArrayReadU64 ix 49 = maxOi) (r65 : byteArrayReadU64 ix 65 = maxStaleness)
    (r73 : byteArrayReadU64 ix 73 = minMm) (r81 : byteArrayReadPubkey ix 81 = Pubkey.zero)
    (r113 : byteArrayReadU64 ix 113 = 0) (r121 : byteArrayReadU16 ix 121 = maxFrontBps)
    (params : MarketParamsOk initPrice imBps mmBps liqFeeBps maxMoveBps maxOi maxStaleness minMm)
    (bounds : AgaveTxBounds c (cmMetas dexKey mktKey mintKey oracleKey) [] ix) :
    ∃ t, Core.dispatch ACC_MEM_LO
        (serializeTx c (cmMetas dexKey mktKey mintKey oracleKey) [] ix pid) = .ok () t ∧
      let post := commitTx c (cmMetas dexKey mktKey mintKey oracleKey) [] t
      (∃ d' m', post.accts dexKey = some d' ∧ post.accts mktKey = some m' ∧
        d'.owner = pid ∧ d'.data.size = Dex.size.toNat ∧
        m'.owner = pid ∧ m'.data.size = Market.size.toNat ∧
        Dex.readBytes d'.data = { Dex.readBytes d.data with
          nextMarketId := (Dex.readBytes d.data).nextMarketId + 1 } ∧
        Market.readBytes m'.data = { zeroMarket' with
          magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := maxFrontBps
          marketId := (Dex.readBytes d.data).nextMarketId
          dex := dexKey, oracleAuth := oracleKey, markPrice := initPrice
          lastOracleSlot := c.slot, maxStaleness := maxStaleness
          imBps := imBps, mmBps := mmBps, liqFeeBps := liqFeeBps, tradeFeeBps := 0
          maxMoveBps := maxMoveBps, maxOi := maxOi, adlLong := ADL_ONE, adlShort := ADL_ONE
          kLong := K_ZERO, kShort := K_ZERO, minMm := minMm,
          rewardRecipient := Pubkey.zero, fundingCfg := 0, premiumEwma := PREM_ZERO }) ∧
      ∀ key, key ≠ dexKey → key ≠ mktKey → post.accts key = c.accts key := by
  let metas := cmMetas dexKey mktKey mintKey oracleKey
  let b : TxSlotBundle c metas [] ix pid 4 :=
    AgaveConstructiveStep.ofBounds bounds (by simpa [metas, cmMetas, mkMetas] using! distinct)
  have nd (i : Fin 4) : b.nonDup i = true := rfl
  obtain ⟨rfl, rfl⟩ : b.acct 0 = d ∧ b.acct 1 = m := ⟨slot_acct b hd, slot_acct b hm⟩
  obtain ⟨wD, wM⟩ : metaIsWritable metas (b.key 0) = true ∧ metaIsWritable metas (b.key 1) = true := by
    simp [metas, cmMetas, mkMetas, TxSlotBundle.key, TxSlotBundle.accMeta, metaIsWritable]
  have ixlen := b.ixSlice_len_toNat
  have szLe := Nat.le_of_eq dsize.symm
  have ms := Nat.le_of_eq msize.symm
  have preD := Dex.readBytes_eq_read_pre b (nd 0) szLe
  have omD := owned_magic b (i := ⟨0, by decide⟩) (nd _) hd downer dsize (by decide) dmagic (err := PErr.invalidMagic)
  have omM := owned_fresh_funded b (i := ⟨1, by decide⟩) (nd _) hm mowner msize (by decide) fresh
    funded
  have hvd : SpanValid (b.dataPtr 0) Dex.size := by simpa [dsize] using (b.slot_spanValid (nd 0)).1
  have hvm : SpanValid (b.dataPtr 1) Market.size := by simpa [msize] using (b.slot_spanValid (nd 1)).1
  have hdm := b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1) szLe ms
  unfold MarketParamsOk at params
  obtain ⟨-, -, -, -, -, ⟨pA, -, pC, -⟩, -, pN⟩ := id params
  have bsp : b.sPre.stackSp = STACK_MEM_HI := rfl
  obtain ⟨q, s1, runQ, hqv, hSp1, _⟩ := Math.mulDiv64Ceil_succeeds maxOi initPrice POS_SCALE
    b.sPre (by decide) (Nat.lt_of_le_of_lt pN (by decide)) (bsp ▸ by decide)
  have frame1 : MemStackOr b.sPre s1 (fun _ => False) := Core.Kernels.Specs.memStackOr_false_of_stack
    (WritesWithin.mulDiv64Ceil_stack_frame _ _ _ q b.sPre s1 (bsp ▸ by decide) (bsp ▸ Nat.le_refl _) runQ)
  have hlo1 : 48 ≤ s1.stackSp.toNat ∧ s1.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s1.stackSp.toNat % 8 = 0 := by
    rcases hSp1 with h | h
    all_goals rw [h, bsp]
    all_goals decide
  let D := Dex.readBytes (b.acct 0).data
  have rD1 : Dex.read s1 (b.dataPtr 0) = D :=
    (Dex.read_eq_of_memStackOr hvd frame1 (fun _ _ h => h)).trans preD.symm
  have frD := (frame1.weaken fun _ h => h.elim).trans_same ((Dex.set_nextMarketId_memStackOr_struct _
    (D.nextMarketId + 1) s1 _ hvd rfl).weaken fun _ => WireAuto.in_dirtyData_base (dirty := [0, 1]) (i := 0)
      (by decide) (nd 0) (Nat.le_trans szLe (Nat.le_add_right ..)))
  have toDirty {S : SvmState} (f : MemStackOr _ S (inSpan (b.dataPtr 1) Market.size)) :
      MemStackOr b.sPre S (b.inDirtyDataSlots [0, 1]) := frD.trans_same (f.weaken fun _ =>
    WireAuto.in_dirtyData_base (dirty := [0, 1]) (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)))
  obtain ⟨rD2, -⟩ := Dex.read_after_set_nextMarketId _ (D.nextMarketId + 1) s1 _ hvd rfl
  rw [rD1] at rD2
  obtain ⟨⟨⟩, s3, zc, sp3, -⟩ := fwd_zeroWords (b.dataPtr 1) 0 (Market.size >>> 3)
    (s1.writeU64 (b.dataPtr 0 + Dex.nextMarketIdOff) (D.nextMarketId + 1)) hvm.2
  obtain ⟨w3, -, -, -, h8, h16, h32, h64, hKey⟩ := zeroInit_all_zero_fields _ Market.size hvm (by decide) zc.run
  have z3 : Market.read s3 (b.dataPtr 1) = zeroMarket' := by
    unfold Market.read zeroMarket' Market.readBytes
    simp (discharger := decide) only [h8, h16, h32, h64, hKey]
    rfl
  have I := mw (fun _ => zeroMarket') ⟨rfl, .refl _ _⟩ hvm (by decide) ⟨z3, w3⟩
  mset magic MAGIC_MARKET
  mset status STATUS_ACTIVE
  mset maxFrontBps maxFrontBps
  mset marketId D.nextMarketId
  have key {S : SvmState} (f : MemStackOr _ S (inSpan (b.dataPtr 1) Market.size)) (i : Fin 4) :
      readPubkey S (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
    (b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots (toDirty f) (nd i))).1
  have c0 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨0, by decide⟩) (nd _) (nd _)
    (off := Market.dexOff) (Nat.le_trans (by decide) ms)
  have I := mw (fun r => {r with dex := dexKey}) I hvm (by decide)
    (key I.2 ⟨0, by decide⟩ ▸ Market.read_after_copy_dex _ _ _ _ hvm c0.1 c0.2 rfl)
  have c3 := b.data_disj_keyPtr (i := ⟨1, by decide⟩) (j := ⟨3, by decide⟩) (nd _) (nd _)
    (off := Market.oracleAuthOff) (Nat.le_trans (by decide) ms)
  have I := mw (fun r => {r with oracleAuth := oracleKey}) I hvm (by decide)
    (key I.2 ⟨3, by decide⟩ ▸ Market.read_after_copy_oracleAuth _ _ _ _ hvm c3.1 c3.2 rfl)
  mset markPrice initPrice
  have slot1 : s1.slot = b.sPre.slot := SvmMetaPres.slot (SvmMetaPres.mdc _ _ _) runQ
  obtain ⟨t11, clk, I⟩ := mclock I hvm sp3 ⟨hlo1.1, hlo1.2.1⟩ hlo1.2.2 (zc.slotEq.trans slot1)
  mset lastOracleSlot b.sPre.slot
  mset maxStaleness maxStaleness
  mset imBps imBps
  mset mmBps mmBps
  mset liqFeeBps liqFeeBps
  mset tradeFeeBps 0
  mset maxMoveBps maxMoveBps
  mset maxOi maxOi
  mset adlLong ADL_ONE
  mset adlShort ADL_ONE
  mset kLong K_ZERO
  mset kShort K_ZERO
  mset minMm minMm
  have hIxSpan : SpanValid (b.ixSlice.ptr + 81) 32 := by
    have hV := b.ixSpanValid
    have h81 : (81 : UInt64).toNat = 81 := rfl
    have h32n : (32 : UInt64).toNat = 32 := rfl
    rw [SpanValid, ixlen, isz] at hV
    exact ⟨by rw [u64_add_toNat_noWrap (by omega), h81]
              omega, by rw [u64_add_toNat_noWrap (by omega), h81, h32n]
                        omega⟩
  have hIxUnch : AccMemUnchanged b.sPre _ b.ixSlice.ptr b.ixSlice.len :=
    b.ix_unchanged_of_memStackOr ((toDirty I.2).weaken fun x ⟨j, hj, hnd, hx⟩ => ⟨j, hj, hnd, by
      have hI := b.slot_info hnd
      have hDat : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
        dataPtr_toNat_of_lt (by have := hI.2.1
                                omega)
      exact ⟨by have := hx.1
                omega, by have := hx.2
                          omega⟩⟩)
  have hIxDisj : spansDisjoint (b.dataPtr 1 + Market.rewardRecipientOff) 32 (b.ixSlice.ptr + 81) 32 := by
    have hV := b.ixSpanValid
    rw [SpanValid, ixlen, isz] at hV
    have hBaseDisj : (b.dataPtr 1).toNat + Market.size.toNat ≤ (b.ixSlice.ptr).toNat := by
      have hB2 : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 ≤ 2 ^ 64 := Nat.le_of_lt b.hB.2.2
      have hLen1 : 1 < b.specs.length := by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        exact Nat.lt_of_lt_of_le (by decide : 1 < 4) b.hLen
      have h1Ptr := b.validInput.accPtr_toNat (k := 1) (Nat.le_of_lt hLen1)
      have hTot := accOffsetNat_add_stride_le_total (accs := b.specs) (k := 1) hLen1
      have hDat : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 :=
        dataPtr_toNat_of_lt (by have hI1 := (b.slot_info (i := (1 : Fin 4)) (nd 1)).2.1
                                change (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size +
                                  ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at hI1
                                omega)
      have hSz1 : (b.acct 1).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
        b.hB.2.1 (b.accMeta 1) (List.getElem_mem (Nat.lt_of_lt_of_le (by decide : 1 < 4) b.hLen))
      have hAcSz : (b.acct 1).data.size.toUInt64.toNat = (b.acct 1).data.size := by
        have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      have hBnd := accStride_bounds (b.acct 1).data.size.toUInt64 (hAcSz.symm ▸ hSz1)
      have hAfter := b.validInput.accPtr_toNat (k := b.specs.length) (Nat.le_refl _)
      change (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs at hAfter
      have hBase : (b.ixSlice.ptr).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
        have h8n : (8 : UInt64).toNat = 8 := rfl
        change (afterAccsPtr ACC_MEM_LO b.specs + 8).toNat = _
        rw [u64_add_toNat_noWrap (by omega), hAfter, h8n]
      have hNd1 : (b.specs[1]'hLen1).isDup = false := b.hNonDup 1 (nd 1)
      have hStrEq : (b.specs[1]'hLen1).stride =
          ((b.acct 1).data.size.toUInt64 + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
        unfold SerializedAccSpec.stride
        rw [hNd1, show (b.specs[1]'hLen1).dataLen = (b.acct 1).data.size.toUInt64 from
          (txAccSpecs_nonDup_fields c metas [] (Nat.lt_of_lt_of_le (by decide : 1 < 4) b.hLen) hNd1).2.2.2.2.2.2]
        rfl
      rw [hStrEq] at hTot
      change (b.slotPtr 1).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat b.specs 1 at h1Ptr
      have hMpi : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
      omega
    have h81 : (81 : UInt64).toNat = 81 := rfl
    have hOff : (Market.rewardRecipientOff).toNat + 32 ≤ Market.size.toNat := by decide
    unfold spansDisjoint
    rw [u64_add_toNat_noWrap (by have := hvm.2
                                 omega), u64_add_toNat_noWrap (by omega), show (32 : UInt64).toNat = 32 from rfl, h81]
    omega
  have hIxRead : ∀ S, AccMemUnchanged b.sPre S b.ixSlice.ptr b.ixSlice.len →
      readPubkey S (b.ixSlice.ptr + 81) = Pubkey.zero := fun S hU => by
    have hEq := readPubkey_eq_of_memEqRange (s2 := b.sPre) (Nat.le_of_lt hIxSpan.2) fun x hx =>
      (hU x (b.ixSpanValid.inSpan_sub (off := 81) (w := 32) (by
        rw [ixlen, isz]
        decide) hx)).symm
    have hW (k : UInt64) (hk : k.toNat ≤ 24) :
        b.sPre.readU64 ((b.ixSlice.ptr + 81) + k) = byteArrayReadU64 ix (81 + k.toNat) := by
      rw [UInt64.add_assoc]
      have h81 : (81 : UInt64).toNat = 81 := rfl
      have hAdd : (81 + k : UInt64).toNat = 81 + k.toNat := u64_add_toNat_noWrap (by omega)
      change b.sPre.readU64 ((ixSlice b).ptr + (81 + k)) = _
      simpa only [hAdd] using readIxWord b (81 + k) (by omega)
    have h0 := hW 0 (by decide)
    rw [u64_add_0] at h0
    exact hEq.trans ((by
      unfold readPubkey byteArrayReadPubkey
      simp only [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]
      rfl : readPubkey b.sPre (b.ixSlice.ptr + 81) = byteArrayReadPubkey ix 81).trans r81)
  have I := mw (fun r => {r with rewardRecipient := Pubkey.zero}) I hvm (by decide)
    (hIxRead _ hIxUnch ▸ Market.read_after_copy_rewardRecipient _ _ _ _ hvm hIxDisj (Nat.le_of_lt hIxSpan.2) rfl)
  mset fundingCfg 0
  mset premiumEwma PREM_ZERO
  obtain ⟨d', hd', dOwn, dSz, _, dRead⟩ := Dex.readBytes_commitTx b rfl (toDirty I.2) (nd 0) hd szLe wD
  obtain ⟨m', hm', mOwn, mSz, _, mRead⟩ := Market.readBytes_commitTx b rfl (toDirty I.2) (nd 1) hm ms wM
  refine ⟨_, ?_, ⟨d', m', hd', hm', dOwn.trans downer, dSz.trans dsize, mOwn.trans mowner, mSz.trans msize,
    dRead.trans ((Dex.read_eq_of_memStackOr hvd I.2 fun _ hx hy => not_inSpan_of_spansDisjoint hdm hy hx).trans
    rD2), mRead.trans I.1⟩, fun key h1 h2 => commitTx_not_writable_eq _ _ _ _ (by
      simp [cmMetas, mkMetas, metaIsWritable, beq_false_of_ne (Ne.symm h1), beq_false_of_ne (Ne.symm h2)])⟩
  have ld {off v : UInt64} (h : byteArrayReadU64 ix off.toNat = v) (fit : off.toNat + 8 ≤ 123 := by decide) :
      loadU64 b.ixSlice.ptr off b.sPre = .ok v b.sPre :=
    (loadU64_ok_iff ..).mpr ⟨((readIxWord b off (by omega)).trans h).symm, rfl⟩
  have ld16 : loadU16 b.ixSlice.ptr 121 b.sPre = .ok maxFrontBps b.sPre := r121 ▸ loadU16_ix b 121 (by omega)
  have hLen : (ixSlice b).len = 123 := UInt64.toNat_inj.mp (ixlen.trans isz)
  rw [route_serialized bounds (by omega), op]
  change Core.SimpleOps.handleCreateMarket ACC_MEM_LO b.sPre = .ok () _
  unfold Core.SimpleOps.handleCreateMarket
  refine bind_step (bind_step (fwd_unpack4 b PErr.aliasedAccounts (Nat.le_refl _) (fun _ _ => rfl)).run rfl)
    (bind_step (guard (hLen ▸ (by decide : decide ((123 : UInt64) >= 81) = true))) ?_)
  dsimp only
  simp only [hLen, show ((123 : UInt64) >= 113) = True from eq_true (by decide),
    show ((123 : UInt64) >= 121) = True from eq_true (by decide),
    show ((123 : UInt64) >= 123) = True from eq_true (by decide),
    show ((123 : UInt64) >= 155) = False from eq_false (by decide),
    show ((123 : UInt64) >= 187) = False from eq_false (by decide), ↓reduceIte]
  refine bind_step (writable b (i := ⟨0, by decide⟩) (nd _) wD) (bind_step omD ?_)
  refine bind_step (bind_step (writable b (i := ⟨1, by decide⟩) (nd _) wM) omM) ?_
  refine bind_step ((Dex.require_quoteMint_ok_iff ..).mpr ⟨(congrArg Dex.quoteMint preD.symm).trans
    (quote.trans (b.lift_read_keyPtr (i := ⟨2, by decide⟩) (nd _)).symm), rfl⟩) ?_
  iterate 10 refine bind_step (ld ‹byteArrayReadU64 ix _ = _›) ?_
  refine bind_step ld16 ?_
  iterate 11 first
    | refine bind_step (fwd_checkedAdd64 _ _ _ (by first | exact pA | exact pC)).run ?_
    | refine bind_step (guard (by simp [params, hMf])) ?_
    | refine bind_step (guard (by decide)) ?_
    | refine bind_step rfl ?_
  refine bind_step runQ (bind_step (guard (decide_eq_true (UInt64.le_iff_toNat_le.mpr (hqv ▸ pN)))) ?_)
  refine bind_step (fieldRun Dex.nextMarketId rD1) (bind_step (fwd_checkedAdd64 D.nextMarketId 1 s1 room).run ?_)
  refine bind_step rfl (bind_step zc.run ?_)
  iterate 7 refine bind_step rfl ?_
  refine bind_step clk ?_
  iterate 18 refine bind_step rfl ?_
  rfl
#print axioms op2_createMarket_front_constructive
end Percolator.Verify.TypedResolveDebtWitnessMktPfl
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtWitnessMktPfl."
