import Percolator.Verify.AbstractRewardOpenWitnessBidExec

/-!
Preconditions (`BidFreshPre`) and fresh-receipt initialization execution (`freshReceipt_exec`)
for constructive forward dispatch of `RewardModule.dispatch` Op 2 (`handleSubmitBid`).
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessBidPre

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxForward LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardDbOp2Tail
open Percolator.Verify.AbstractRewardOpenWitnessBidExec

/-- Preconditions for constructive forward execution of `RewardModule.dispatch` Op 2
(`handleSubmitBid`) on a fresh zeroed `BidReceipt`. -/
structure BidFreshPre (s : SvmState)
    (cfg ep rc bd bTok esc tm tp : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (amount : UInt64) : Prop where
  parse : parseIxOnly ACC_MEM_LO s = .ok (8, cfg, ix, progId) s
  ixLen : ix.len = 9
  ixOp : s.mem (ix.ptr + 0) = 2
  ixAmt : s.readU64 (ix.ptr + 1) = amount
  amtPos : 0 < amount.toNat
  c1 : AccountView.nextCursor cfg s = .ok ep s
  c2 : AccountView.nextCursor ep s = .ok rc s
  c3 : AccountView.nextCursor rc s = .ok bd s
  c4 : AccountView.nextCursor bd s = .ok bTok s
  c5 : AccountView.nextCursor bTok s = .ok esc s
  c6 : AccountView.nextCursor esc s = .ok tm s
  c7 : AccountView.nextCursor tm s = .ok tp s
  ndAll : ∀ a ∈ [cfg, ep, rc, bd, bTok, esc, tm, tp], s.mem a = ABI.nonDupMarker
  sBd : s.mem (bd + ABI.accIsSignerOffset) ≠ 0
  sRc : s.mem (rc + ABI.accIsSignerOffset) ≠ 0
  wEp : s.mem (ep + ABI.accIsWritableOffset) ≠ 0
  wRc : s.mem (rc + ABI.accIsWritableOffset) ≠ 0
  cfgOwn : accOwner s cfg = readPubkey s progId
  cfgLen : s.readU64 (cfg + ABI.accDataLenOffset) = RewOff.size
  cfgMagic : s.readU32 (cfg.dataPtr + RewOff.magic) = MAGIC_REWARD
  epOwn : accOwner s ep = readPubkey s progId
  epLen : s.readU64 (ep + ABI.accDataLenOffset) = EpochOff.size
  epMagic : s.readU32 (ep.dataPtr + EpochOff.magic) = MAGIC_EPOCH
  epCfg : readPubkey s (ep.dataPtr + EpochOff.cfg) = accKey s cfg
  rcOwn : accOwner s rc = readPubkey s progId
  rcLen : s.readU64 (rc + ABI.accDataLenOffset) = BidOff.size
  rcFunded : s.readU64 (rc + ABI.accLamportsOffset) ≠ 0
  rcMagic0 : s.readU32 (rc.dataPtr + BidOff.magic) = 0
  actPos : 0 < (s.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epAct : accKey s ep = readPubkey s (cfg.dataPtr + RewOff.activeEpochAcc)
  epUnset : s.mem (ep.dataPtr + EpochOff.settled) = 0
  slotLt : s.slot.toNat < (s.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat
  cfgEsc : accKey s esc = readPubkey s (cfg.dataPtr + RewOff.targetEscrow)
  cfgTm : accKey s tm = readPubkey s (cfg.dataPtr + RewOff.targetMint)
  cfgTp : accKey s tp = readPubkey s (cfg.dataPtr + RewOff.targetTokProg)
  tokNeEsc : accKey s bTok ≠ accKey s esc
  sumOk : (s.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat + amount.toNat +
    (s.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  balOk : (splBalance s esc).toNat + amount.toNat < 2 ^ 64
  spTop : s.stackSp = STACK_MEM_HI
  baseNone : s.cpiBaselineMem = none
  callerSig : SplTokenSpecs.accCallerSigner s bd = true
  xfer : TransferInputs s tp bTok tm esc bd amount (s.mem (cfg.dataPtr + RewOff.targetDecimals))
  ixV : SpanValid ix.ptr 9
  progV : SpanValid progId 32
  rcMem : inAccMem rc 88
  bTokMem : inAccMem bTok 88
  escMem : inAccMem esc 88
  tmMem : inAccMem tm 88
  tpMem : inAccMem tp 88
  cfgV : SpanValid cfg.dataPtr 400
  epV : SpanValid ep.dataPtr 112
  rcV : SpanValid rc.dataPtr 120
  bTokV : SpanValid bTok.dataPtr 165
  escV : SpanValid esc.dataPtr 165
  cfgKV : SpanValid cfg.keyPtr 32
  epKV : SpanValid ep.keyPtr 32
  bdKV : SpanValid bd.keyPtr 32
  rcDisjCfg : spansDisjoint rc.dataPtr 120 cfg.dataPtr 400
  rcDisjEp : spansDisjoint rc.dataPtr 120 ep.dataPtr 112
  rcDisjCfgK : spansDisjoint rc.dataPtr 120 cfg.keyPtr 32
  rcDisjEpK : spansDisjoint rc.dataPtr 120 ep.keyPtr 32
  rcDisjBdK : spansDisjoint rc.dataPtr 120 bd.keyPtr 32
  rcDisjXfer : ∀ x, (inSpan tp 88 x ∨ inSpan bTok 253 x ∨ inSpan tm 170 x ∨
      inSpan esc 253 x ∨ inSpan bd 88 x) → ¬ inSpan rc.dataPtr 120 x
  epDisjBal : ∀ x, transferBalanceWrites bTok esc x → ¬ inSpan ep.dataPtr 112 x
  rcDisjBal : ∀ x, transferBalanceWrites bTok esc x → ¬ inSpan rc.dataPtr 120 x

/-- Constructive execution of the fresh `BidReceipt` initialization block in `handleSubmitBid`,
establishing all receipt fields and exact memory frame `MemStackOr s t (inSpan rc.dataPtr 120)`. -/
theorem freshReceipt_exec {cfg ep rc bd : AccountView} {epId : UInt64} {s : SvmState}
    (rcV : SpanValid rc.dataPtr 120)
    (ckV : SpanValid cfg.keyPtr 32) (ekV : SpanValid ep.keyPtr 32) (bkV : SpanValid bd.keyPtr 32)
    (dCK : spansDisjoint rc.dataPtr 120 cfg.keyPtr 32)
    (dEK : spansDisjoint rc.dataPtr 120 ep.keyPtr 32)
    (dBK : spansDisjoint rc.dataPtr 120 bd.keyPtr 32) :
    ∃ t, (do
        zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
        storeU32 rc.dataPtr BidOff.magic MAGIC_BID
        pubkeyCopy (rc.dataPtr + BidOff.cfg) cfg.keyPtr
        pubkeyCopy (rc.dataPtr + BidOff.epochAcc) ep.keyPtr
        pubkeyCopy (rc.dataPtr + BidOff.bidder) bd.keyPtr
        storeU64 rc.dataPtr BidOff.epochId epId) s = .ok () t ∧
      MemStackOr s t (inSpan rc.dataPtr 120) ∧
      t.stackSp = s.stackSp ∧ t.slot = s.slot ∧ t.txDataAllocated = s.txDataAllocated ∧
      t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
      t.cpiBaselineMem = s.cpiBaselineMem ∧ t.linkedCalleeProgs = s.linkedCalleeProgs ∧
      t.callerSlotPrivileges = s.callerSlotPrivileges ∧
      t.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID ∧
      readPubkey t (rc.dataPtr + BidOff.cfg) = readPubkey s cfg.keyPtr ∧
      readPubkey t (rc.dataPtr + BidOff.epochAcc) = readPubkey s ep.keyPtr ∧
      readPubkey t (rc.dataPtr + BidOff.bidder) = readPubkey s bd.keyPtr ∧
      t.readU64 (rc.dataPtr + BidOff.epochId) = epId ∧
      t.readU64 (rc.dataPtr + BidOff.amount) = 0 := by
  obtain ⟨s1, h1, m1⟩ := zeroWords_exec rc.dataPtr (BidOff.size >>> 3).toNat 0 (BidOff.size >>> 3) s rfl
  let s2 := s1.writeU32 (rc.dataPtr + BidOff.magic) MAGIC_BID
  obtain ⟨s3, h3, m3⟩ := pubkeyCopy_exec (rc.dataPtr + BidOff.cfg) cfg.keyPtr s2
  obtain ⟨s4, h4, m4⟩ := pubkeyCopy_exec (rc.dataPtr + BidOff.epochAcc) ep.keyPtr s3
  obtain ⟨s5, h5, m5⟩ := pubkeyCopy_exec (rc.dataPtr + BidOff.bidder) bd.keyPtr s4
  let t := s5.writeU64 (rc.dataPtr + BidOff.epochId) epId
  have hRun : (do
      zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
      storeU32 rc.dataPtr BidOff.magic MAGIC_BID
      pubkeyCopy (rc.dataPtr + BidOff.cfg) cfg.keyPtr
      pubkeyCopy (rc.dataPtr + BidOff.epochAcc) ep.keyPtr
      pubkeyCopy (rc.dataPtr + BidOff.bidder) bd.keyPtr
      storeU64 rc.dataPtr BidOff.epochId epId) s = .ok () t :=
    (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, rfl,
      (bind_ok_iff ..).mpr ⟨(), s3, h3, (bind_ok_iff ..).mpr ⟨(), s4, h4,
      (bind_ok_iff ..).mpr ⟨(), s5, h5, rfl⟩⟩⟩⟩⟩
  obtain ⟨hFr, _, _, hMag, hCfg, hEp, hId, hAmt⟩ := freshReceipt_spec rcV ckV ekV dCK dEK hRun
  have hBd : readPubkey t (rc.dataPtr + BidOff.bidder) = readPubkey s bd.keyPtr := by
    have hFB := rcV.field_noWrap (off := BidOff.bidder) (w := 32) (by decide)
    have hFE := rcV.field_noWrap (off := BidOff.epochId) (w := 8) (by decide)
    have hD5 : spansDisjoint (rc.dataPtr + BidOff.bidder) 32 bd.keyPtr 32 := by
      unfold spansDisjoint at dBK ⊢
      have : (120 : UInt64).toNat = 120 := rfl
      have : (BidOff.bidder : UInt64).toNat = 72 := rfl
      have : (32 : UInt64).toNat = 32 := rfl
      omega
    have hEq5 := (pubkeyCopy_ok_iff _ _ _ _ hD5 hFB.2.1 (Nat.le_of_lt bkV.2)).mp h5
    have hDisjBE : spansDisjoint (rc.dataPtr + BidOff.epochId) 8 (rc.dataPtr + BidOff.bidder) 32 := by
      unfold spansDisjoint
      have : (BidOff.bidder : UInt64).toNat = 72 := rfl
      have : (BidOff.epochId : UInt64).toNat = 104 := rfl
      have : (8 : UInt64).toNat = 8 := rfl
      have : (32 : UInt64).toNat = 32 := rfl
      omega
    have hT5 : readPubkey t (rc.dataPtr + BidOff.bidder) =
        readPubkey s5 (rc.dataPtr + BidOff.bidder) :=
      readPubkey_eq_of_mem_agree hFB.2.1 fun x hx =>
        mem_writeU64_outside_span _ _ _ _ hFE.2.1 (not_inSpan_of_spansDisjoint hDisjBE (by
          unfold inSpanNat at hx
          unfold inSpan
          have : (32 : UInt64).toNat = 32 := rfl
          omega))
    have hS5 : readPubkey s5 (rc.dataPtr + BidOff.bidder) = readPubkey s4 bd.keyPtr := by
      rw [hEq5]
      exact readPubkey_writePubkey_same _ _ _ hFB.2.1
    have hFr4 : MemStackOr s s4 (inSpan rc.dataPtr 120) := by
      have hSub : (do
          zeroWords rc.dataPtr 0 (BidOff.size >>> 3)
          storeU32 rc.dataPtr BidOff.magic MAGIC_BID
          pubkeyCopy (rc.dataPtr + BidOff.cfg) cfg.keyPtr
          pubkeyCopy (rc.dataPtr + BidOff.epochAcc) ep.keyPtr) s = .ok () s4 :=
        (bind_ok_iff ..).mpr ⟨(), s1, h1, (bind_ok_iff ..).mpr ⟨(), s2, rfl,
          (bind_ok_iff ..).mpr ⟨(), s3, h3, h4⟩⟩⟩
      svm_symexec hSub
      svm_pres_close
    have h4S : readPubkey s4 bd.keyPtr = readPubkey s bd.keyPtr :=
      readPubkey_eq_of_mem_agree (Nat.le_of_lt bkV.2) fun x hx => hFr4 x fun h => by
        rcases h with hLo | hIn
        · have := bkV.1
          have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
          unfold inSpanNat at hx
          omega
        · exact not_inSpan_of_spansDisjoint dBK (by
            unfold inSpanNat at hx
            unfold inSpan
            have : (32 : UInt64).toNat = 32 := rfl
            omega) hIn
    exact hT5.trans (hS5.trans h4S)
  exact ⟨t, hRun, hFr, m5.1.trans (m4.1.trans (m3.1.trans m1.1)),
    m5.2.1.trans (m4.2.1.trans (m3.2.1.trans m1.2.1)),
    m5.2.2.1.trans (m4.2.2.1.trans (m3.2.2.1.trans m1.2.2.1)),
    m5.2.2.2.1.trans (m4.2.2.2.1.trans (m3.2.2.2.1.trans m1.2.2.2.1)),
    m5.2.2.2.2.1.trans (m4.2.2.2.2.1.trans (m3.2.2.2.2.1.trans m1.2.2.2.2.1)),
    m5.2.2.2.2.2.1.trans (m4.2.2.2.2.2.1.trans (m3.2.2.2.2.2.1.trans m1.2.2.2.2.2.1)),
    m5.2.2.2.2.2.2.1.trans (m4.2.2.2.2.2.2.1.trans (m3.2.2.2.2.2.2.1.trans m1.2.2.2.2.2.2.1)),
    m5.2.2.2.2.2.2.2.trans (m4.2.2.2.2.2.2.2.trans (m3.2.2.2.2.2.2.2.trans m1.2.2.2.2.2.2.2)),
    hMag, hCfg, hEp, hBd, hId, hAmt⟩

end Percolator.Verify.AbstractRewardOpenWitnessBidPre

#print axioms Percolator.Verify.AbstractRewardOpenWitnessBidPre.freshReceipt_exec
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessBidPre."