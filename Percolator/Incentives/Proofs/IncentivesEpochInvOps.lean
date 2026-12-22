import Percolator.Incentives.Proofs.IncentivesAdmin
import Percolator.Incentives.Proofs.IncentivesClose
import Percolator.Incentives.Proofs.IncentivesClaimOp3
import Percolator.Incentives.Proofs.IncentivesOp5Custody

/-!
# Percolator.Incentives.Proofs.IncentivesEpochInvOps

Pure list/arithmetic lemmas, shared `WritesOnly` slot-header readback, and the complete Op 0
(`handleInitWithGenesisTargets`, both `ix.size = 113` and multi-target `ix.size > 113`) chain-level
specification for `EpochCapSumInv`.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.MathSpecs
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

/-! ### 1. Pure List & Arithmetic Lemmas -/

theorem sum_map_erase_add {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) :
    ∀ (l : List α) (x : α), l.Nodup → x ∈ l →
      (l.map f).sum = f x + ((l.erase x).map f).sum
  | [], _, _, h => nomatch h
  | a :: t, x, hNd, hMem => by
    simp only [List.nodup_cons] at hNd
    by_cases hEq : a = x
    · subst hEq
      simp only [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have hNe : (a == x) = false := beq_false_of_ne hEq
      have hInT : x ∈ t := by
        simp only [List.mem_cons] at hMem
        exact hMem.resolve_left (Ne.symm hEq)
      rw [List.erase_cons_tail (by simp [hNe])]
      simp only [List.map_cons, List.sum_cons]
      have ih := sum_map_erase_add f t x hNd.2 hInT
      omega

theorem sum_map_le_of_nodup_subset {α β : Type} [BEq α] [LawfulBEq α]
    (cap : α × β → Nat) (f : α → Nat) :
    ∀ (pools : List (α × β)) (targets : List α),
      targets.Nodup → (pools.map Prod.fst).Nodup →
      (∀ tp ∈ pools, (0 < cap tp → tp.1 ∈ targets) ∧ cap tp ≤ f tp.1) →
      (pools.map cap).sum ≤ (targets.map f).sum
  | [], _, _, _, _ => Nat.zero_le _
  | tp :: rest, targets, hTnd, hPnd, hAll => by
    simp only [List.map_cons, List.nodup_cons, List.sum_cons] at hPnd ⊢
    have hHead := hAll tp (List.mem_cons_self ..)
    by_cases hPos : 0 < cap tp
    · have hIn : tp.1 ∈ targets := hHead.1 hPos
      have hEraseNd : (targets.erase tp.1).Nodup := hTnd.erase tp.1
      have ih := sum_map_le_of_nodup_subset cap f rest (targets.erase tp.1) hEraseNd hPnd.2
        (fun q hq => by
          have hQ := hAll q (List.mem_cons_of_mem _ hq)
          refine ⟨fun hQp => ?_, hQ.2⟩
          have hNe : q.1 ≠ tp.1 := fun hEq =>
            hPnd.1 (List.mem_map.mpr ⟨q, hq, hEq⟩)
          exact (List.mem_erase_of_ne hNe).mpr (hQ.1 hQp))
      have hSplit := sum_map_erase_add f targets tp.1 hTnd hIn
      have hLe := hHead.2
      omega
    · have hZ : cap tp = 0 := by omega
      have ih := sum_map_le_of_nodup_subset cap f rest targets hTnd hPnd.2
        (fun q hq => hAll q (List.mem_cons_of_mem _ hq))
      omega

theorem effValue_le_tgtBound (t : IncentiveTarget) (e : UInt64) :
    (effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch e).toNat ≤ tgtBound t := by
  unfold effValue tgtBound targetWeightBound
  by_cases h0 : t.pendingActivateEpoch = 0
  · simp only [h0, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.le_refl]
  · have hBne : (t.pendingActivateEpoch != 0) = true := bne_iff_ne.mpr h0
    simp only [hBne, Bool.true_and]
    split
    · by_cases hGt : t.pendingWeight > t.activeWeight
      · simp [hGt]
      · have hLe := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hGt)
        simp [hGt, hLe]
    · by_cases hGt : t.pendingWeight > t.activeWeight
      · have hLt := UInt64.lt_iff_toNat_lt.mp hGt
        simp [hGt]
        omega
      · simp [hGt]

theorem effValue_before_activate (active pending activate e : UInt64)
    (hLt : e.toNat < activate.toNat) :
    effValue active pending activate e = active := by
  unfold effValue
  have hNotGe : ¬ (e ≥ activate) := fun h =>
    Nat.not_lt_of_le (UInt64.le_iff_toNat_le.mp h) hLt
  simp [hNotGe]

theorem sum_base_div_le (base : Nat) :
    ∀ (ws : List Nat), ws.sum ≤ 10_000 → (ws.map fun w => base * w / 10_000).sum ≤ base := by
  have hDivAdd : ∀ a b : Nat, a / 10_000 + b / 10_000 ≤ (a + b) / 10_000 := fun a b =>
    (Nat.le_div_iff_mul_le (by decide)).mpr (by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self a 10_000) (Nat.div_mul_le_self b 10_000))
  have hAux : ∀ (l : List Nat), (l.map fun w => base * w / 10_000).sum ≤ base * l.sum / 10_000 := by
    intro l
    induction l with
    | nil => simp
    | cons w rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hDiv := hDivAdd (base * w) (base * rest.sum)
      rw [Nat.mul_add]
      omega
  intro ws hSum
  have h1 := hAux ws
  have h2 : base * ws.sum / 10_000 ≤ base * 10_000 / 10_000 :=
    Nat.div_le_div_right (Nat.mul_le_mul_left base hSum)
  have h3 : base * 10_000 / 10_000 = base := Nat.mul_div_cancel base (by decide)
  omega

theorem pda_canonical_unique {tag : UInt32} {k1 : Pubkey} {k2 : List UInt8}
    {pid a₁ a₂ : Pubkey}
    (h1 : isCanonicalIncPda tag k1 k2 pid a₁) (h2 : isCanonicalIncPda tag k1 k2 pid a₂) :
    a₁ = a₂ := by
  obtain ⟨b1, hb1⟩ := h1
  obtain ⟨b2, hb2⟩ := h2
  have hEq := hb1.symm.trans hb2
  have hPair := Option.some.inj hEq
  have hBytes : pubkeyToBytes a₁ = pubkeyToBytes a₂ := (Prod.mk.inj hPair).1
  exact pubkeyToBytes_injective hBytes

theorem incBaseMint_le_terminal {init ramp terminal e : Nat} :
    incBaseMint init ramp terminal e ≤ terminal := by
  unfold incBaseMint
  exact Nat.min_le_left _ _

theorem incOk_false_runInc {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} (hFalse : incOk c pid ms sg ix = false) :
    runInc c pid ms sg ix = c := by
  unfold incOk at hFalse
  unfold runInc executeChainTxn
  dsimp only
  cases hD : Percolator.IncentivesModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
  | ok _ _ => simp [hD, Contract.succeeded] at hFalse
  | err _ _ => rfl

/-! ### 2. Shared `WritesOnly` Slot Header & Owner Readback -/

theorem slot_hdr_kept_of_data_writesOnly {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {post : SvmState} {DirtyKeys : Pubkey → Prop}
    {written : List (Ptr × UInt64)} (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hWO : WritesOnly (serializeTx c ms sg ix pid) post written)
    (hIn : ∀ w ∈ written, ∃ (i : Nat) (hi : i < ms.length),
      DirtyKeys (ms[i]'hi).key ∧
      w.1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i) ∧
      w.2.toNat ≤ (c.acctOrEmpty (ms[i]'hi).key).data.size + ABI.maxPermittedDataIncrease.toNat)
    {j : Nat} (hj : j < ms.length) (hW : metaIsWritable ms (ms[j]'hj).key = true)
    (hPos : 0 < (c.acctOrEmpty (ms[j]'hj).key).data.size) :
    ((commitTx c ms sg post).accts (ms[j]'hj).key).isSome ∧
    ((commitTx c ms sg post).acctOrEmpty (ms[j]'hj).key).owner =
      (c.acctOrEmpty (ms[j]'hj).key).owner ∧
    ((commitTx c ms sg post).acctOrEmpty (ms[j]'hj).key).data.size =
      (c.acctOrEmpty (ms[j]'hj).key).data.size ∧
    BytesMatch post (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j))
      ((commitTx c ms sg post).acctOrEmpty (ms[j]'hj).key).data := by
  have hMM := mem_eq_of_data_writesOnly S hWO hIn
  have hHdr := hMM.2 j hj
  have hBM := bytesMatch_post_of_hdr_kept S hLive hj hW hPos hHdr.1 hHdr.2
  have hnd := nonDup_of_local S hj
  have hI := serializeTx_slot_info c ms sg ix pid S.bounds hj hnd
  have hSome : ∃ a0, c.accts (ms[j]'hj).key = some a0 := by
    cases hc : c.accts (ms[j]'hj).key with
    | none => simp [Chain.acctOrEmpty, hc] at hPos
    | some a0 => exact ⟨a0, rfl⟩
  obtain ⟨a0, ha0⟩ := hSome
  have hLamNe : post.readU64
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) ≠ 0 := by
    rw [hHdr.1, hI.2.2.2.2.2.1, Chain.acctOrEmpty, ha0]
    exact hLive (ms[j]'hj).key hW a0 ha0
  have hPost := commitTx_slot_live c ms sg post hW hj rfl hnd hLamNe
  have hOwnPost : readPubkey post
      (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) =
      (c.acctOrEmpty (ms[j]'hj).key).owner := by
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h1 := hI.1
    have h2 := hI.2.1
    have hOP : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 := by
      unfold AccountView.ownerPtr
      rw [u64_add_toNat_noWrap (by omega), h40]
    refine (readPubkey_eq_of_memEqRange (by omega) fun x hx => ?_).trans hI.2.2.2.2.1
    unfold inSpan at hx
    exact hWO x (by omega) fun w hw hInW => by
      obtain ⟨i, hi, _, hw1, hw2⟩ := hIn w hw
      rw [hw1] at hInW
      have hDPi := dataPtr_toNat_eq pid S.bounds hi (nonDup_of_local S hi)
      unfold inSpan at hInW
      by_cases hij : i = j
      · subst hij
        omega
      · rcases slot_disjoint_ne S hi hj hij with hlt | hgt
        · omega
        · omega
  refine ⟨?_, ?_, hBM.1, hBM.2⟩
  · rw [hPost]
    rfl
  · unfold Chain.acctOrEmpty
    rw [hPost]
    exact hOwnPost

/-! ### 3. Op 0 (`handleInitWithGenesisTargets`) Complete Genesis Specification -/

private theorem init_extra_full {input : Ptr} {s s' : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitIncentives input s = .ok () s') :
    ∃ n cfg ix progId, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      3 ≤ n.toNat ∧ 113 ≤ ix.len.toNat ∧
      accOwner s cfg = readPubkey s progId ∧
      s.readU64 (cfg + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU32 (AccountView.dataPtr cfg + 0) = 0 ∧
      s.readU8 (cfg + ABI.accIsWritableOffset) ≠ 0 ∧
      s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat - 144 ≤ s'.stackSp.toNat ∧
      (SpanValid (AccountView.dataPtr cfg) IncentiveConfig.size →
        WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size)] ∧
        let c' := IncentiveConfig.read s' (AccountView.dataPtr cfg)
        c'.magic = INC_CFG_MAGIC ∧ 0 < c'.epochLenSlots.toNat ∧
        c'.initEpochMint.toNat ≤ c'.terminalEpochMint.toNat ∧
        c'.genesisSlot = s.slot ∧ c'.weightReserve = 0) := by
  unfold handleInitIncentives checkRec checkSplMint at h
  simp only [bind_assoc] at h
  svm_symexec h
  have hN3 : 3 ≤ v.1.toNat := UInt64.le_iff_toNat_le.mp hreq.1
  have hIx113 : 113 ≤ v.2.2.1.len.toNat := UInt64.le_iff_toNat_le.mp hreq.2
  have hSpLo : s.stackSp.toNat - 144 ≤ s'.stackSp.toNat := by
    unfold MathSpecs.StackStep at *
    omega
  have hSpHi' : s'.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hframe.spLe hHi
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, hparse, hN3, hIx113, hreq_1, hreq_2, hreq_3, hreq_5,
    hSpHi', hSpLo, fun valid => ?_⟩
  refine ⟨by close_writes_only hframe, by svm_struct_update, ?_, ?_, ?_, by svm_struct_update⟩
  · have hEp : (IncentiveConfig.read s' (AccountView.dataPtr v.2.1)).epochLenSlots =
        s.readU64 (v.2.2.1.ptr + 25) := by svm_struct_update
    rw [hEp]
    have h2 := UInt64.le_iff_toNat_le.mp hreq_11.1
    exact Nat.lt_of_lt_of_le (by decide) h2
  · have hI : (IncentiveConfig.read s' (AccountView.dataPtr v.2.1)).initEpochMint =
        s.readU64 (v.2.2.1.ptr + 1) := by svm_struct_update
    have hT : (IncentiveConfig.read s' (AccountView.dataPtr v.2.1)).terminalEpochMint =
        s.readU64 (v.2.2.1.ptr + 17) := by svm_struct_update
    rw [hI, hT]
    exact UInt64.le_iff_toNat_le.mp hreq_10.2
  · have hG : (IncentiveConfig.read s' (AccountView.dataPtr v.2.1)).genesisSlot = s₁.slot := by
      svm_struct_update
    exact hG.trans hF₁.slotEq

private theorem initGenesisTarget_spec {cfg target : AccountView} {progId ixEntry : Ptr}
    {idx maxTargets weightSum newSum : UInt64} {s s' : SvmState}
    (hLo : 120 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAboveCfg : AboveStack (AccountView.keyPtr cfg) 32)
    (h : initGenesisTarget cfg target progId ixEntry idx maxTargets weightSum s = .ok newSum s') :
    accOwner s target = readPubkey s progId ∧
    s.readU64 (target + ABI.accDataLenOffset) = IncentiveTarget.size ∧
    s.readU8 (target + ABI.accIsWritableOffset) ≠ 0 ∧
    (IncentiveTarget.read s (AccountView.dataPtr target)).magic = 0 ∧
    newSum.toNat ≤ BPS_DEN.toNat ∧
    s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.stackSp.toNat - 112 ≤ s'.stackSp.toNat ∧
    (SpanValid (AccountView.dataPtr target) IncentiveTarget.size →
      spansDisjoint (AccountView.dataPtr target) IncentiveTarget.size
        (AccountView.keyPtr cfg) 32 →
      WritesOnly s s' [(AccountView.dataPtr target, IncentiveTarget.size)] ∧
      let t' := IncentiveTarget.read s' (AccountView.dataPtr target)
      t'.magic = INC_TARGET_MAGIC ∧ t'.cfg = accKey s cfg ∧
      t'.pendingWeight = 0 ∧ t'.pendingActivateEpoch = 0 ∧
      newSum.toNat = weightSum.toNat + t'.activeWeight.toNat) := by
  unfold initGenesisTarget checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  have hNewLe : newSum.toNat ≤ BPS_DEN.toNat := by
    rw [hret]
    exact UInt64.le_iff_toNat_le.mp hreq_6
  have hSpLo : s.stackSp.toNat - 112 ≤ s'.stackSp.toNat := by
    unfold MathSpecs.StackStep at *
    omega
  have hSpHi' : s'.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hframe.spLe hHi
  have hMag0 : (IncentiveTarget.read s (AccountView.dataPtr target)).magic = 0 := hreq_3
  refine ⟨hreq_1, hreq_2, hreq, hMag0, hNewLe, hSpHi', hSpLo, fun valid hDisj => ?_⟩
  have hWO : WritesOnly s s' [(AccountView.dataPtr target, IncentiveTarget.size)] := by
    close_writes_only hframe
  have hAct : (IncentiveTarget.read s' (AccountView.dataPtr target)).activeWeight =
      s.readU64 (ixEntry + 65) := by svm_struct_update
  have hCfg : (IncentiveTarget.read s' (AccountView.dataPtr target)).cfg = accKey s cfg := by
    have validCfgKey : SpanValid (AccountView.keyPtr cfg) 32 := ⟨hAboveCfg.1, hAboveCfg.2⟩
    have hC := (copyPubkeyAt_spec valid (by decide)
      (spansDisjoint_sub_left valid (by decide) hDisj) (Nat.le_of_lt hAboveCfg.2) hcopy).1
    exact (by svm_struct_update : (IncentiveTarget.read s' (AccountView.dataPtr target)).cfg =
      (IncentiveTarget.read _ (AccountView.dataPtr target)).cfg).trans
      (hC.trans (by svm_struct_update : readPubkey _ (AccountView.keyPtr cfg) =
        readPubkey s (AccountView.keyPtr cfg)))
  refine ⟨hWO, by svm_struct_update, hCfg, by svm_struct_update, by svm_struct_update, ?_⟩
  rw [hAct, hret]
  exact MathAuto.toNat_add_eq hadd

private theorem initGenesisDone_spec {cfg : AccountView} {idx weightSum : UInt64} {s s' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : initGenesisDone cfg idx weightSum s = .ok () s') :
    SpanValid (AccountView.dataPtr cfg) IncentiveConfig.size →
      WritesOnly s s' [(AccountView.dataPtr cfg, IncentiveConfig.size)] ∧
      let c0 := IncentiveConfig.read s (AccountView.dataPtr cfg)
      let c' := IncentiveConfig.read s' (AccountView.dataPtr cfg)
      c'.magic = c0.magic ∧ incFrozenEq c0 c' ∧ c'.weightReserve = weightSum := by
  unfold initGenesisDone at h
  svm_symexec h
  intro valid
  refine ⟨by close_writes_only hframe, by svm_struct_update,
    ⟨by svm_struct_update, by svm_struct_update, by svm_struct_update,
     by svm_struct_update, by svm_struct_update, by svm_struct_update,
     by svm_struct_update, by svm_struct_update, by svm_struct_update,
     by svm_struct_update, by svm_struct_update, by svm_struct_update,
     by svm_struct_update⟩,
    by svm_struct_update⟩

private def GenLoopInv (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (s1 : SvmState) (count k : Nat) (sum : UInt64) (s : SvmState) : Prop :=
  let s0 := serializeTx c ms sg ix pid
  let cfgPtr := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
  k ≤ count ∧ count ≤ 15 ∧ 3 + count ≤ ms.length ∧
  s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
  STACK_MEM_HI.toNat - 144 - k * 112 ≤ s.stackSp.toNat ∧
  WritesOnly s0 s
    ((AccountView.dataPtr cfgPtr, IncentiveConfig.size) ::
      (List.range k).map fun i =>
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i)),
          IncentiveTarget.size)) ∧
  IncentiveConfig.read s (AccountView.dataPtr cfgPtr) =
    IncentiveConfig.read s1 (AccountView.dataPtr cfgPtr) ∧
  sum.toNat ≤ BPS_DEN.toNat ∧
  (∀ (i : Nat), i < k → (hj : 3 + i < ms.length) →
    let j := 3 + i
    let tk := (ms[j]'hj).key
    let tPtr := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
    let tS := IncentiveTarget.read s (AccountView.dataPtr tPtr)
    (c.acctOrEmpty tk).owner = pid ∧ (c.acctOrEmpty tk).data.size = 144 ∧
    metaIsWritable ms tk = true ∧ (tgtOf c tk).magic = 0 ∧
    tS.magic = INC_TARGET_MAGIC ∧ tS.cfg = (ms[0]'(by omega)).key ∧
    tS.pendingWeight = 0 ∧ tS.pendingActivateEpoch = 0) ∧
  ((List.range k).map fun i =>
    (IncentiveTarget.read s
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i)))).activeWeight.toNat).sum =
    sum.toNat

private def GenFinalSpec (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (pid : Pubkey) (s1 : SvmState) (count : Nat) (post : SvmState) : Prop :=
  let s0 := serializeTx c ms sg ix pid
  let cfgPtr := accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0
  count ≤ 15 ∧ 3 + count ≤ ms.length ∧
  WritesOnly s0 post
    ((AccountView.dataPtr cfgPtr, IncentiveConfig.size) ::
      (List.range count).map fun i =>
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i)),
          IncentiveTarget.size)) ∧
  let c1 := IncentiveConfig.read s1 (AccountView.dataPtr cfgPtr)
  let c' := IncentiveConfig.read post (AccountView.dataPtr cfgPtr)
  c'.magic = c1.magic ∧ incFrozenEq c1 c' ∧ c'.weightReserve.toNat ≤ BPS_DEN.toNat ∧
  (∀ (i : Nat), i < count → (hj : 3 + i < ms.length) →
    let j := 3 + i
    let tk := (ms[j]'hj).key
    let tPtr := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j
    let t' := IncentiveTarget.read post (AccountView.dataPtr tPtr)
    (c.acctOrEmpty tk).owner = pid ∧ (c.acctOrEmpty tk).data.size = 144 ∧
    metaIsWritable ms tk = true ∧ (tgtOf c tk).magic = 0 ∧
    t'.magic = INC_TARGET_MAGIC ∧ t'.cfg = (ms[0]'(by omega)).key ∧
    t'.pendingWeight = 0 ∧ t'.pendingActivateEpoch = 0) ∧
  ((List.range count).map fun i =>
    (IncentiveTarget.read post
      (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i)))).activeWeight.toNat).sum =
    c'.weightReserve.toNat

private theorem writesOnly_trans_append {s0 s1 s2 : SvmState} {w1 w2 : List (Ptr × UInt64)}
    (h1 : WritesOnly s0 s1 w1) (h2 : WritesOnly s1 s2 w2) :
    WritesOnly s0 s2 (w1 ++ w2) := fun x hx hNot =>
  (h2 x hx fun w hw => hNot w (List.mem_append_right _ hw)).trans
    (h1 x hx fun w hw => hNot w (List.mem_append_left _ hw))

private theorem writesOnly_mono {s0 s1 : SvmState} {w1 w2 : List (Ptr × UInt64)}
    (h1 : WritesOnly s0 s1 w1) (hSub : ∀ w ∈ w1, w ∈ w2) : WritesOnly s0 s1 w2 :=
  fun x hx hNot => h1 x hx fun w hw => hNot w (hSub w hw)

private theorem read_cfg_eq_of_writesOnly {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sa sb : SvmState} {j : Nat}
    (S : LocalTxSetup c ms sg ix pid) (h0 : 0 < ms.length) (hj : j < ms.length) (hNe : 0 ≠ j)
    (hWO : WritesOnly sa sb
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j), IncentiveTarget.size)]) :
    IncentiveConfig.read sb (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) =
      IncentiveConfig.read sa (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) := by
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSp0 := slot_spanValid S h0 (sz := IncentiveConfig.size) (le_size_add_pad (by decide))
  have hDisj := slot_data_disjoint S h0 hj hNe (sz1 := IncentiveConfig.size)
    (sz2 := IncentiveTarget.size) (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
  exact IncentiveConfig.read_eq_of_mem_agree hSp0 fun x hx =>
    (hWO x (by
      have := hSp0.1
      have := hx.1
      omega) (fun w hw hIn => by
      simp only [List.mem_singleton] at hw
      rw [hw] at hIn
      dsimp only at hIn
      unfold spansDisjoint at hDisj
      unfold inSpan at hx hIn
      omega)).symm

private theorem read_tgt_eq_of_writesOnly {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sa sb : SvmState} {i j : Nat} {sz : UInt64}
    (S : LocalTxSetup c ms sg ix pid) (hi : i < ms.length) (hj : j < ms.length) (hNe : i ≠ j)
    (hSz : sz.toNat ≤ ABI.maxPermittedDataIncrease.toNat)
    (hWO : WritesOnly sa sb
      [(AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j), sz)]) :
    IncentiveTarget.read sb (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)) =
      IncentiveTarget.read sa (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i)) := by
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hSpi := slot_spanValid S hi (sz := IncentiveTarget.size) (le_size_add_pad (by decide))
  have hDisj := slot_data_disjoint S hi hj hNe (sz1 := IncentiveTarget.size) (sz2 := sz)
    (le_size_add_pad (by decide)) (le_size_add_pad hSz)
  exact IncentiveTarget.read_eq_of_mem_agree hSpi fun x hx =>
    (hWO x (by
      have := hSpi.1
      have := hx.1
      omega) (fun w hw hIn => by
      simp only [List.mem_singleton] at hw
      rw [hw] at hIn
      dsimp only at hIn
      unfold spansDisjoint at hDisj
      unfold inSpan at hx hIn
      omega)).symm

private theorem valid_of_genLoopInv {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s1 s : SvmState} {count k : Nat} {sum : UInt64}
    (S : LocalTxSetup c ms sg ix pid) (hInv : GenLoopInv c ms sg ix pid s1 count k sum s) :
    ValidSerializedInput s ACC_MEM_LO (txAccSpecs c ms sg) (UInt64.ofNat ix.size) := by
  let s0 := serializeTx c ms sg ix pid
  have hv := serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  obtain ⟨hkC, _, h3C, _, _, hWO, _⟩ := hInv
  have hNoHdr : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
      (∀ (i : Nat) (hi : i < ms.length),
        ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) i))
            ABI.maxPermittedDataIncrease x) →
      s.mem x = s0.mem x := fun x hx hOut =>
    hWO x (by omega) fun w hw hIn => by
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hw
      rcases hw with rfl | ⟨i, hi, rfl⟩
      · have h208 : IncentiveConfig.size.toNat ≤ ABI.maxPermittedDataIncrease.toNat := by decide
        dsimp only at hIn
        unfold inSpan at hIn
        exact hOut 0 (by omega) ⟨hIn.1, by omega⟩
      · have h144 : IncentiveTarget.size.toNat ≤ ABI.maxPermittedDataIncrease.toNat := by decide
        dsimp only at hIn
        unfold inSpan at hIn
        exact hOut (3 + i) (by omega) ⟨hIn.1, by omega⟩
  have hSlotEnd (j : Nat) (hj : j < ms.length) :
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88 +
        (c.acctOrEmpty (ms[j]'hj).key).data.size + ABI.maxPermittedDataIncrease.toNat ≤
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat := by
    have hj' : j < (txAccSpecs c ms sg).length := txAccSpecs_length c ms sg ▸ hj
    have hnd := nonDup_of_local S hj
    have hndS : ((txAccSpecs c ms sg)[j]'hj').isDup = false := hnd
    have hStr := hv.slotsValid j hj'
    unfold ValidAccSlot at hStr
    rw [hndS] at hStr
    simp only [Bool.false_eq_true, ↓reduceIte] at hStr
    have hSB := accStride_bounds ((txAccSpecs c ms sg)[j]'hj').dataLen hStr.2.2.2.2.2.2.2.2
    have hSEq : ((txAccSpecs c ms sg)[j]'hj').stride =
        (((txAccSpecs c ms sg)[j]'hj').dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride
      simp [hndS]
    rw [← hSEq] at hSB
    have hTot := accOffsetNat_add_stride_le_total hj'
    have hAcc := hv.accPtr_toNat (Nat.le_of_lt hj')
    have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
        ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := hv.accPtr_toNat (Nat.le_refl _)
    have hDl : ((txAccSpecs c ms sg)[j]'hj').dataLen.toNat =
        (c.acctOrEmpty (ms[j]'hj).key).data.size := by
      have hF := txAccSpecs_nonDup_fields c ms sg hj hnd
      have hSz := S.bounds.2.1 (ms[j]'hj) (List.getElem_mem hj)
      rw [hF.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  have hAft : (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c ms sg) := hv.accPtr_toNat (Nat.le_refl _)
  have hNoWrap := hv.noWrap
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  refine ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64, ?_, fun j hj => ?_, ?_⟩
  · refine (readU64_eq_of_memEqRange (by omega) fun x hx => hNoHdr x (by
      unfold inSpan at hx
      omega) fun i hi hIn => by
      have hAccI := hv.accPtr_toNat (k := i) (Nat.le_of_lt (txAccSpecs_length c ms sg ▸ hi))
      have hDPi := dataPtr_toNat_eq pid S.bounds hi (nonDup_of_local S hi)
      unfold inSpan at hx hIn
      omega).trans hv.numAccsEq
  · have hjM : j < ms.length := txAccSpecs_length c ms sg ▸ hj
    have hnd := nonDup_of_local S hjM
    have hndS : ((txAccSpecs c ms sg)[j]'hj).isDup = false := hnd
    have hs := hv.slotsValid j hj
    unfold ValidAccSlot at hs ⊢
    rw [hndS] at hs ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    have hIj := serializeTx_slot_info c ms sg ix pid S.bounds hjM hnd
    have h1 := hIj.1
    have h2 := hIj.2.1
    have hHdrMem (x : Ptr) (hx1 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat ≤ x.toNat)
        (hx2 : x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 88) :
        s.mem x = s0.mem x :=
      hNoHdr x (by omega) fun i hi hIn => by
        have hDPi := dataPtr_toNat_eq pid S.bounds hi (nonDup_of_local S hi)
        unfold inSpan at hIn
        by_cases hij : i = j
        · subst hij
          omega
        · rcases slot_disjoint_ne S hi hjM hij with hlt | hgt
          · omega
          · omega
    have hB (off : UInt64) (offN : Nat) (hoff : off.toNat = offN) (hle : offN < 88) :
        s.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + off) =
          s0.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + off) := by
      have hP : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + offN := by
        rw [MathAuto.toNat_add_eq (by omega), hoff]
      exact hHdrMem _ (by omega) (by omega)
    have hK : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) =
        readPubkey s0 (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) := by
      have hkp := keyPtr_toNat_eq pid S.bounds hjM hnd
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hHdrMem x (by omega) (by omega)
    have hO : readPubkey s (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) =
        readPubkey s0 (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) := by
      have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
      have hop : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 := by
        unfold AccountView.ownerPtr
        rw [u64_add_toNat_noWrap (by omega), h40]
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hHdrMem x (by omega) (by omega)
    have hL : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) =
        s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset) := by
      have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
      have hlp : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 72 := by
        rw [u64_add_toNat_noWrap (by omega), h72]
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hHdrMem x (by omega) (by omega)
    have hD : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
        s0.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) := by
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      have hdp : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 80 := by
        rw [u64_add_toNat_noWrap (by omega), h80]
      exact readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hHdrMem x (by omega) (by omega)
    exact ⟨(hHdrMem _ (Nat.le_refl _) (by omega)).trans hs.1,
      (hB ABI.accIsSignerOffset 1 rfl (by decide)).trans hs.2.1,
      (hB ABI.accIsWritableOffset 2 rfl (by decide)).trans hs.2.2.1,
      (hB ABI.accIsExecutableOffset 3 rfl (by decide)).trans hs.2.2.2.1,
      hK.trans hs.2.2.2.2.1, hO.trans hs.2.2.2.2.2.1, hL.trans hs.2.2.2.2.2.2.1,
      hD.trans hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2⟩
  · refine (readU64_eq_of_memEqRange (by omega) fun x hx => hNoHdr x (by
      unfold inSpan at hx
      omega) fun i hi hIn => by
      have hEnd := hSlotEnd i hi
      have hDPi := dataPtr_toNat_eq pid S.bounds hi (nonDup_of_local S hi)
      unfold inSpan at hx hIn
      omega).trans hv.ixLenEq

private theorem genLoop_done {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s1 s post : SvmState} {count : Nat} {sum : UInt64}
    (S : LocalTxSetup c ms sg ix pid) (hInv : GenLoopInv c ms sg ix pid s1 count count sum s)
    (hDone : initGenesisDone (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) (UInt64.ofNat count) sum s =
      .ok () post) :
    GenFinalSpec c ms sg ix pid s1 count post := by
  obtain ⟨_, hC15, h3C, hSpHi, _, hWO, hCfgEq, hSumLe, hTgts, hSumEq⟩ := hInv
  have hSpan0 := slot_spanValid S (j := 0) (by omega) (sz := IncentiveConfig.size)
    (le_size_add_pad (by decide))
  obtain ⟨hWODone, hMag, hFrz, hRes⟩ := initGenesisDone_spec hSpHi hDone hSpan0
  rw [hCfgEq] at hMag hFrz
  have hWOPost : WritesOnly (serializeTx c ms sg ix pid) post
      ((AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0), IncentiveConfig.size) ::
        (List.range count).map fun i =>
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i)),
            IncentiveTarget.size)) :=
    writesOnly_mono (writesOnly_trans_append hWO hWODone) fun w hw => by
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with h1 | rfl
      · exact h1
      · exact List.mem_cons_self ..
  have hTgtEq (i : Nat) (hi : i < count) :
      IncentiveTarget.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i))) =
        IncentiveTarget.read s
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i))) :=
    read_tgt_eq_of_writesOnly S (i := 3 + i) (j := 0) (by omega) (by omega) (by omega)
      (by decide) hWODone
  refine ⟨hC15, h3C, hWOPost, hMag, hFrz, ?_, fun i hi hj => ?_, ?_⟩
  · rw [hRes]
    exact hSumLe
  · dsimp only
    rw [hTgtEq i hi]
    exact hTgts i hi hj
  · rw [hRes, ← hSumEq]
    congr 1
    exact List.map_congr_left fun i hi => by
      rw [hTgtEq i (List.mem_range.mp hi)]

private theorem genLoop_step {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s1 s post : SvmState} {n count maxTargets : UInt64}
    {k : Nat} {sum : UInt64} {nextStep : AccountView → UInt64 → UInt64 → SolanaM Unit}
    (S : LocalTxSetup c ms sg ix pid)
    (_hIxLen : 114 + count.toNat * 73 ≤ ix.size)
    (hInv : GenLoopInv c ms sg ix pid s1 count.toNat k sum s)
    (hNext : ∀ s' newSum,
      GenLoopInv c ms sg ix pid s1 count.toNat (k + 1) newSum s' →
      nextStep (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + (k + 1)))
        (UInt64.ofNat (k + 1)) newSum s' = .ok () post →
      GenFinalSpec c ms sg ix pid s1 count.toNat post)
    (hStep : initGenesisStep n (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 114)
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + k))
      (UInt64.ofNat k) count maxTargets sum nextStep s = .ok () post) :
    GenFinalSpec c ms sg ix pid s1 count.toNat post := by
  have hInvSave := hInv
  obtain ⟨hkC, hC15, h3C, hSpHi, hSpLo, hWO, hCfgEq, hSumLe, hTgts, hSumEq⟩ := hInv
  have hkLt64 : k < 2 ^ 64 := by omega
  have hkNat : (UInt64.ofNat k).toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hkLt64]
  unfold initGenesisStep at hStep
  by_cases hLt : UInt64.ofNat k < count
  · rw [ite_eq_left hLt] at hStep
    have hkLtC : k < count.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp hLt
      omega
    obtain ⟨_, sA, hReqN, hRest⟩ := (bind_ok_iff ..).mp hStep
    obtain ⟨_, hSA⟩ := (require_ok_iff ..).mp hReqN
    subst sA
    obtain ⟨newSum, s', hTgtExec, hAfter⟩ := (bind_ok_iff ..).mp hRest
    have hStackBig : 3000 ≤ STACK_MEM_HI.toNat := by decide
    have hSp120 : 120 ≤ s.stackSp.toNat := by omega
    have hAbvCfg := slot_key_aboveStack S (j := 0) (by omega)
    obtain ⟨hOwnS, hLenS, hWrS, hMag0S, hNewLe, hSpHi', hSpLo', hPostT⟩ :=
      initGenesisTarget_spec hSp120 hSpHi hAbvCfg hTgtExec
    have hvS := valid_of_genLoopInv S ⟨hkC, hC15, h3C, hSpHi, hSpLo, hWO, hCfgEq, hSumLe, hTgts, hSumEq⟩
    have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hPidS : readPubkey s (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size) =
        pid := by
      have hP0 := serializeTx_progId_eq c ms sg ix pid S.bounds
      have hDisjP (j : Nat) (hj : j < ms.length) :=
        serializeTx_nonDup_disj_progId c ms sg ix pid S.bounds hj (nonDup_of_local S hj)
      have hPAbv := progId_aboveStack S
      have h32 : (32 : UInt64).toNat = 32 := rfl
      refine (readPubkey_eq_of_memEqRange (by
        have := (hDisjP 0 (by omega)).2
        omega) fun x hx => ?_).trans hP0
      unfold inSpan at hx
      exact hWO x (by omega) fun w hw hInW => by
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hw
        rcases hw with rfl | ⟨i, hi, rfl⟩
        · have hDP0 := dataPtr_toNat_eq pid S.bounds (j := 0) (by omega) (nonDup_of_local S (by omega))
          have hD := hDisjP 0 (by omega)
          have h208 : IncentiveConfig.size.toNat = 208 := rfl
          have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          dsimp only at hInW
          unfold inSpan at hInW
          omega
        · have hDPi := dataPtr_toNat_eq pid S.bounds (j := 3 + i) (by omega)
            (nonDup_of_local S (by omega))
          have hD := hDisjP (3 + i) (by omega)
          have h144 : IncentiveTarget.size.toNat = 144 := rfl
          have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
          dsimp only at hInW
          unfold inSpan at hInW
          omega
    have hSlotK := hvS.slotsValid (3 + k) (by
      rw [txAccSpecs_length]
      omega)
    have hndK := nonDup_of_local S (j := 3 + k) (by omega)
    have hndKS : ((txAccSpecs c ms sg)[3 + k]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false := hndK
    unfold ValidAccSlot at hSlotK
    rw [hndKS] at hSlotK
    simp only [Bool.false_eq_true, ↓reduceIte] at hSlotK
    have hFK := txAccSpecs_nonDup_fields c ms sg (j := 3 + k) (by omega) hndK
    have hOwnK : (c.acctOrEmpty (ms[3 + k]'(by omega)).key).owner = pid := by
      have h1 : accOwner s (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + k)) =
          (c.acctOrEmpty (ms[3 + k]'(by omega)).key).owner := hSlotK.2.2.2.2.2.1.trans hFK.2.1
      rw [h1, hPidS] at hOwnS
      exact hOwnS
    have hSzK : (c.acctOrEmpty (ms[3 + k]'(by omega)).key).data.size = 144 := by
      have h1 : s.readU64 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + k) + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (ms[3 + k]'(by omega)).key).data.size :=
        hSlotK.2.2.2.2.2.2.2.1.trans hFK.2.2.2.2.2.2
      rw [h1] at hLenS
      have hSzLt := S.bounds.2.1 (ms[3 + k]'(by omega)) (List.getElem_mem (by omega))
      have h2 := congrArg UInt64.toNat hLenS
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h2
      exact h2
    have hSpanK := slot_spanValid S (j := 3 + k) (by omega) (sz := IncentiveTarget.size)
      (le_size_add_pad (by decide))
    have hDisj0 := slot_data_disjoint_key S (i := 3 + k) (j := 0) (sz1 := IncentiveTarget.size)
      (by omega) (by omega) (by omega) (by
        rw [hSzK]
        decide)
    obtain ⟨hWOK, hMagK, hCfgK, hPWK, hPAK, hSumAdd⟩ := hPostT hSpanK hDisj0
    have hWrK : metaIsWritable ms (ms[3 + k]'(by omega)).key = true := by
      have h1 : s.readU8 (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + k) + ABI.accIsWritableOffset) =
          if metaIsWritable ms (ms[3 + k]'(by omega)).key = true then 1 else 0 :=
        hSlotK.2.2.1.trans hFK.2.2.2.2.1
      rw [h1] at hWrS
      cases hM : metaIsWritable ms (ms[3 + k]'(by omega)).key
      · simp [hM] at hWrS
      · rfl
    have hPreTgtK : (tgtOf c (ms[3 + k]'(by omega)).key).magic = 0 := by
      have hPreEq : IncentiveTarget.read s (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + k))) =
          IncentiveTarget.read (serializeTx c ms sg ix pid)
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + k))) := by
        exact IncentiveTarget.read_eq_of_mem_agree hSpanK fun x hx =>
          (hWO x (by
            have := hSpanK.1
            have := hx.1
            omega) fun w hw hInW => by
            simp only [List.mem_cons, List.mem_map, List.mem_range] at hw
            rcases hw with rfl | ⟨i, hi, rfl⟩
            · have hD := slot_data_disjoint S (i := 3 + k) (j := 0) (by omega) (by omega) (by omega)
                (sz1 := IncentiveTarget.size) (sz2 := IncentiveConfig.size)
                (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
              dsimp only at hInW
              unfold spansDisjoint at hD
              unfold inSpan at hx hInW
              omega
            · have hD := slot_data_disjoint S (i := 3 + k) (j := 3 + i) (by omega) (by omega)
                (by omega) (sz1 := IncentiveTarget.size) (sz2 := IncentiveTarget.size)
                (le_size_add_pad (by decide)) (le_size_add_pad (by decide))
              dsimp only at hInW
              unfold spansDisjoint at hD
              unfold inSpan at hx hInW
              omega).symm
      rw [hPreEq, ((bytesMatch_pre S (j := 3 + k) (by omega)).target hSzK).symm] at hMag0S
      exact hMag0S
    have hKey0S : accKey s (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0) = (ms[0]'(by omega)).key := by
      have hSlot0 := hvS.slotsValid 0 (by
        rw [txAccSpecs_length]
        omega)
      have hnd0 := nonDup_of_local S (j := 0) (by omega)
      have hnd0S : ((txAccSpecs c ms sg)[0]'(by
        rw [txAccSpecs_length]
        omega)).isDup = false := hnd0
      unfold ValidAccSlot at hSlot0
      rw [hnd0S] at hSlot0
      simp only [Bool.false_eq_true, ↓reduceIte] at hSlot0
      have hF0 := txAccSpecs_nonDup_fields c ms sg (j := 0) (by omega) hnd0
      exact hSlot0.2.2.2.2.1.trans hF0.1
    rw [hKey0S] at hCfgK
    have hInvNext : GenLoopInv c ms sg ix pid s1 count.toNat (k + 1) newSum s' := by
      have hWO' : WritesOnly (serializeTx c ms sg ix pid) s'
          ((AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0), IncentiveConfig.size) ::
            (List.range (k + 1)).map fun i =>
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i)),
                IncentiveTarget.size)) :=
        writesOnly_mono (writesOnly_trans_append hWO hWOK) fun w hw => by
          simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
            List.not_mem_nil, or_false] at hw ⊢
          rcases hw with (rfl | ⟨i, hi, rfl⟩) | rfl
          · exact Or.inl rfl
          · exact Or.inr ⟨i, by omega, rfl⟩
          · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
      have hCfgEq' : IncentiveConfig.read s'
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) =
          IncentiveConfig.read s1 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)) :=
        (read_cfg_eq_of_writesOnly S (by omega) (by omega) (by omega) hWOK).trans hCfgEq
      have hPrevEq (i : Nat) (hi : i < k) :
          IncentiveTarget.read s'
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i))) =
            IncentiveTarget.read s
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i))) :=
        read_tgt_eq_of_writesOnly S (i := 3 + i) (j := 3 + k) (by omega) (by omega) (by omega)
          (by decide) hWOK
      refine ⟨by omega, hC15, h3C, hSpHi', by omega, hWO', hCfgEq', hNewLe, fun i hi hj => ?_, ?_⟩
      · by_cases hik : i = k
        · subst hik
          exact ⟨hOwnK, hSzK, hWrK, hPreTgtK, hMagK, hCfgK, hPWK, hPAK⟩
        · dsimp only
          rw [hPrevEq i (by omega)]
          exact hTgts i (by omega) hj
      · rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hMapEq : (List.range k).map (fun i =>
            (IncentiveTarget.read s'
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i)))).activeWeight.toNat) =
            (List.range k).map (fun i =>
              (IncentiveTarget.read s
                (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) (3 + i)))).activeWeight.toNat) :=
          List.map_congr_left fun i hi => by
            rw [hPrevEq i (List.mem_range.mp hi)]
        rw [hMapEq, hSumEq, hSumAdd]
    have hAdd1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := UInt64.toNat_inj.mp (by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [MathAuto.toNat_add_eq (by omega), hkNat, h1,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
    rw [hAdd1] at hAfter
    by_cases hLt2 : UInt64.ofNat (k + 1) < count
    · rw [ite_eq_left hLt2] at hAfter
      obtain ⟨nxt, sN, hNC, hNextRun⟩ := (bind_ok_iff ..).mp hAfter
      have hvS' := valid_of_genLoopInv S hInvNext
      have hNC' := hvS'.nextCursor_at (k := 3 + k) (by
        rw [txAccSpecs_length]
        omega)
      obtain ⟨hNxtEq, hSN⟩ := SvmStep.ok.inj (hNC.symm.trans hNC')
      subst hNxtEq
      subst sN
      exact hNext s' newSum hInvNext (by
        have hIdx : 3 + k + 1 = 3 + (k + 1) := by omega
        rw [hIdx] at hNextRun
        exact hNextRun)
    · rw [ite_eq_right hLt2] at hAfter
      have hEqC : k + 1 = count.toNat := by
        have hNotLt := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hLt2)
        have hK1 : (UInt64.ofNat (k + 1)).toNat = k + 1 := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      rw [← hEqC] at hInvNext ⊢
      exact genLoop_done S hInvNext hAfter
  · rw [ite_eq_right hLt] at hStep
    have hEqC : k = count.toNat := by
      have hNotLt := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hLt)
      omega
    rw [← hEqC] at hInvSave ⊢
    exact genLoop_done S hInvSave hStep

private theorem initGenesisBound15_spec {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s1 post : SvmState} {n count maxTargets : UInt64}
    (S : LocalTxSetup c ms sg ix pid)
    (hIxLen : 114 + count.toNat * 73 ≤ ix.size)
    (hInv0 : GenLoopInv c ms sg ix pid s1 count.toNat 0 0 s1)
    (hRun : initGenesisBound15 n (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + UInt64.ofNat ix.size)
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c ms sg) + 8 + 114)
      (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 3) count maxTargets s1 = .ok () post) :
    GenFinalSpec c ms sg ix pid s1 count.toNat post := by
  unfold initGenesisBound15 at hRun
  refine genLoop_step (k := 0) S hIxLen hInv0 (fun s1' sum1 hInv1 h1 =>
    genLoop_step (k := 1) S hIxLen hInv1 (fun s2' sum2 hInv2 h2 =>
    genLoop_step (k := 2) S hIxLen hInv2 (fun s3' sum3 hInv3 h3 =>
    genLoop_step (k := 3) S hIxLen hInv3 (fun s4' sum4 hInv4 h4 =>
    genLoop_step (k := 4) S hIxLen hInv4 (fun s5' sum5 hInv5 h5 =>
    genLoop_step (k := 5) S hIxLen hInv5 (fun s6' sum6 hInv6 h6 =>
    genLoop_step (k := 6) S hIxLen hInv6 (fun s7' sum7 hInv7 h7 =>
    genLoop_step (k := 7) S hIxLen hInv7 (fun s8' sum8 hInv8 h8 =>
    genLoop_step (k := 8) S hIxLen hInv8 (fun s9' sum9 hInv9 h9 =>
    genLoop_step (k := 9) S hIxLen hInv9 (fun s10' sum10 hInv10 h10 =>
    genLoop_step (k := 10) S hIxLen hInv10 (fun s11' sum11 hInv11 h11 =>
    genLoop_step (k := 11) S hIxLen hInv11 (fun s12' sum12 hInv12 h12 =>
    genLoop_step (k := 12) S hIxLen hInv12 (fun s13' sum13 hInv13 h13 =>
    genLoop_step (k := 13) S hIxLen hInv13 (fun s14' sum14 hInv14 h14 =>
    genLoop_step (k := 14) S hIxLen hInv14 (fun s15' sum15 hInv15 h15 => by
      have hEq15 : 15 = count.toNat := by
        have := hInv15.1
        have := hInv15.2.1
        omega
      rw [← hEq15] at hInv15 ⊢
      exact genLoop_done S hInv15 h15) h14) h13) h12) h11) h10) h9) h8) h7) h6) h5) h4) h3) h2) h1) hRun

theorem op0_epoch_inv_spec {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray}
    (S : LocalTxSetup c ms sg ix pid) (hLive : IncLive c ms)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 0)
    (hOk : incOk c pid ms sg ix = true) :
    ∃ cfg mint tokProg rest, ∃ targets : List Pubkey,
      ms = cfg :: mint :: tokProg :: rest ∧ 113 ≤ ix.size ∧
      (c.acctOrEmpty cfg.key).owner = pid ∧
      (c.acctOrEmpty cfg.key).data.size = IncentiveConfig.size.toNat ∧
      (cfgOf c cfg.key).magic = 0 ∧
      let c' := runInc c pid ms sg ix
      let cfg' := cfgOf c' cfg.key
      (c'.accts cfg.key).isSome ∧ (c'.acctOrEmpty cfg.key).owner = pid ∧
      (c'.acctOrEmpty cfg.key).data.size = IncentiveConfig.size.toNat ∧
      cfg'.magic = INC_CFG_MAGIC ∧ 0 < cfg'.epochLenSlots.toNat ∧
      cfg'.initEpochMint.toNat ≤ cfg'.terminalEpochMint.toNat ∧
      cfg'.genesisSlot = c.slot ∧ cfg'.weightReserve.toNat ≤ BPS_DEN.toNat ∧
      targets.Nodup ∧ (∀ tk ∈ targets, tk ≠ cfg.key) ∧
      (∀ tk ∈ targets,
        (tgtOf c tk).magic = 0 ∧
        (c'.accts tk).isSome ∧ (c'.acctOrEmpty tk).owner = pid ∧
        (c'.acctOrEmpty tk).data.size = IncentiveTarget.size.toNat ∧
        (tgtOf c' tk).magic = INC_TARGET_MAGIC ∧ (tgtOf c' tk).cfg = cfg.key) ∧
      (targets.map fun tk => tgtBound (tgtOf c' tk)).sum ≤ cfg'.weightReserve.toNat ∧
      (∀ k, k ≠ cfg.key → k ∉ targets → c'.accts k = c.accts k) := by
  let s0 := serializeTx c ms sg ix pid
  obtain ⟨post, hDisp⟩ := incOk_iff_ok.mp hOk
  have hRun : handleInitWithGenesisTargets ACC_MEM_LO s0 = .ok () post :=
    (dispatch_eq_of_opcode (op := 0) (opcodeInput_of_bounds S.bounds 0 (by omega) hTag)).symm.trans hDisp
  unfold handleInitWithGenesisTargets at hRun
  obtain ⟨_, s1, hInit, hAfter⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨n, cfgV, ixS, progIdV, hp, hN3, hIx113, hCfgOwnS, hCfgLenS, hCfgMag0S, hCfgWrS,
    hSp1Hi, hSp1Lo, hInitPost⟩ := init_extra_full (sp_ge 145 (by decide)) sp_le hInit
  obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hMs3 : 3 ≤ ms.length := by
    have hLt := (serializeTx_valid_input_of_bounds c ms sg ix pid S.bounds).lenLt64
    rw [txAccSpecs_length] at hLt
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at hN3
    exact hN3
  have hIx113' : 113 ≤ ix.size := by
    have hLt := S.bounds.2.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hIx113
    exact hIx113
  rcases ms with _ | ⟨cfg, ms1⟩
  · simp at hMs3
  rcases ms1 with _ | ⟨mint, ms2⟩
  · simp at hMs3
  rcases ms2 with _ | ⟨tokProg, rest⟩
  · simp at hMs3
  have hSpan0 := slot_spanValid S (j := 0) (by simp) (sz := IncentiveConfig.size)
    (le_size_add_pad (by decide))
  obtain ⟨hWO1, hMag1, hEp1, hInitLe1, hGen1, hRes1⟩ := hInitPost hSpan0
  have hCfgOwn : (c.acctOrEmpty cfg.key).owner = pid := by
    have hI0 := serializeTx_slot_info c (cfg :: mint :: tokProg :: rest) sg ix pid S.bounds
      (j := 0) (by simp) (nonDup_of_local S (j := 0) (by simp))
    have hPid := serializeTx_progId_eq c (cfg :: mint :: tokProg :: rest) sg ix pid S.bounds
    unfold accOwner at hCfgOwnS
    rw [hI0.2.2.2.2.1, hPid] at hCfgOwnS
    exact hCfgOwnS
  have hCfgSz : (c.acctOrEmpty cfg.key).data.size = 208 := by
    have h := slot_dataLen_toNat S (j := 0) (by simp)
    rw [hCfgLenS] at h
    exact h.symm
  have hCfgMag0 : (cfgOf c cfg.key).magic = 0 := by
    have h := congrArg IncentiveConfig.magic ((bytesMatch_pre S (j := 0) (by simp)).cfg hCfgSz)
    exact h.trans hCfgMag0S
  have hCfgWr : metaIsWritable (cfg :: mint :: tokProg :: rest) cfg.key = true :=
    slot_writable_meta S (j := 0) (by simp) hCfgWrS
  have hRunEq : runInc c pid (cfg :: mint :: tokProg :: rest) sg ix =
      commitTx c (cfg :: mint :: tokProg :: rest) sg post :=
    runInc_of_ok hDisp
  have hInv0Base : GenLoopInv c (cfg :: mint :: tokProg :: rest) sg ix pid s1 0 0 0 s1 := by
    refine ⟨Nat.le_refl _, by decide, by simp, hSp1Hi, ?_, hWO1, rfl, by decide,
      fun i hi _ => False.elim (Nat.not_lt_zero i hi), rfl⟩
    have hSpS0 : (serializeTx c (cfg :: mint :: tokProg :: rest) sg ix pid).stackSp.toNat =
        STACK_MEM_HI.toNat := rfl
    simp only [Nat.zero_mul, Nat.sub_zero]
    omega
  have hv1 := valid_of_genLoopInv S hInv0Base
  obtain ⟨⟨n1, cfg1, ix1, prog1⟩, s1', hp1, hBranch⟩ := (bind_ok_iff ..).mp hAfter
  have hp1' := hv1.parseIxOnly_valid
  rw [txAccSpecs_length] at hp1'
  obtain ⟨hP1Eq, hS1Eq⟩ := SvmStep.ok.inj (hp1.symm.trans hp1')
  cases hP1Eq
  subst s1'
  by_cases hGt : (UInt64.ofNat ix.size : UInt64) > 113
  · simp only [hGt, ↓reduceIte] at hBranch
    have hIx114 : 114 ≤ ix.size := by
      have hLt := S.bounds.2.2
      have := UInt64.lt_iff_toNat_lt.mp hGt
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
      have h113n : (113 : UInt64).toNat = 113 := rfl
      omega
    simp only [loadU8, loadU64, rawLoadU8_ok_iff, rawLoadU64_ok_iff,
      require_ok_iff, bind_ok_iff] at hBranch
    obtain ⟨_, s2, ⟨_, hS2⟩, initCnt, s3, ⟨hCntR, hS3⟩, _, s4, ⟨hCntBnd, hS4⟩,
      entryBytes, s5, hMul, needed, s6, hAdd, _, s7, ⟨hLenNeed, hS7⟩,
      maxT, s8, ⟨_, hS8⟩, _, s9, ⟨_, hS9⟩, _, s10, ⟨hNNeed, hS10⟩,
      mV, s11, hNC0, tV, s12, hNC1, fV, s13, hNC2, hBoundRun⟩ := hBranch
    subst s2
    subst s3
    subst s4
    subst s7
    subst s8
    subst s9
    subst s10
    have hCntLe15 : initCnt.toUInt64.toNat ≤ 15 :=
      UInt64.le_iff_toNat_le.mp (of_decide_eq_true (Bool.and_eq_true .. |>.mp hCntBnd).2)
    have hM := (checkedMul64_ok_iff ..).mp hMul
    have hA := (checkedAdd64_ok_iff ..).mp hAdd
    have hNeedEq : needed.toNat = 114 + initCnt.toUInt64.toNat * 73 := by
      have h73 : (73 : UInt64).toNat = 73 := rfl
      have h114n : (114 : UInt64).toNat = 114 := rfl
      rw [hA.2.2.1, h114n, hM.2.2.1, h73]
    have hIxNeed : 114 + initCnt.toUInt64.toNat * 73 ≤ ix.size := by
      have hLt := S.bounds.2.2
      have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLenNeed)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h1
      omega
    have hMsNeed : 3 + initCnt.toUInt64.toNat ≤ (cfg :: mint :: tokProg :: rest).length := by
      have hLt := hv1.lenLt64
      rw [txAccSpecs_length] at hLt
      have h1 := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNNeed)
      have h3 : (3 : UInt64).toNat = 3 := rfl
      rw [MathAuto.toNat_add_eq (by omega), h3,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt] at h1
      exact h1
    have hS5 := hM.2.2.2
    have hS6 := hA.2.2.2
    rw [hS5] at hS6
    rw [hS6] at hNC0
    have hNC0' := hv1.nextCursor_at (k := 0) (by
      rw [txAccSpecs_length]
      omega)
    obtain ⟨hMV, hS11⟩ := SvmStep.ok.inj (hNC0.symm.trans hNC0')
    subst hMV
    subst s11
    have hNC1' := hv1.nextCursor_at (k := 1) (by
      rw [txAccSpecs_length]
      omega)
    obtain ⟨hTV, hS12⟩ := SvmStep.ok.inj (hNC1.symm.trans hNC1')
    subst hTV
    subst s12
    have hNC2' := hv1.nextCursor_at (k := 2) (by
      rw [txAccSpecs_length]
      omega)
    obtain ⟨hFV, hS13⟩ := SvmStep.ok.inj (hNC2.symm.trans hNC2')
    subst hFV
    subst s13
    have hInv0 : GenLoopInv c (cfg :: mint :: tokProg :: rest) sg ix pid s1
        initCnt.toUInt64.toNat 0 0 s1 :=
      ⟨Nat.zero_le _, hCntLe15, hMsNeed, hSp1Hi, by
        have hSpS0 : (serializeTx c (cfg :: mint :: tokProg :: rest) sg ix pid).stackSp.toNat =
            STACK_MEM_HI.toNat := rfl
        simp only [Nat.zero_mul, Nat.sub_zero]
        omega, hWO1, rfl, by decide, fun i hi _ => False.elim (Nat.not_lt_zero i hi), rfl⟩
    have hFin := initGenesisBound15_spec S hIxNeed hInv0 hBoundRun
    obtain ⟨_, _, hWOPost, hMagP, hFrzP, hResLeP, hTgtsP, hSumP⟩ := hFin
    let ms' := cfg :: mint :: tokProg :: rest
    let targets : List Pubkey := (List.finRange initCnt.toUInt64.toNat).map fun i =>
      (ms'[3 + i.val]'(by
        have := i.isLt
        dsimp only [ms']
        omega)).key
    have hInW : ∀ w ∈ ((AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 0),
          IncentiveConfig.size) ::
          (List.range initCnt.toUInt64.toNat).map fun i =>
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) (3 + i)),
              IncentiveTarget.size)),
        ∃ (i : Nat) (hi : i < ms'.length),
          ((ms'[i]'hi).key = cfg.key ∨ (ms'[i]'hi).key ∈ targets) ∧
          w.1 = AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) i) ∧
          w.2.toNat ≤ (c.acctOrEmpty (ms'[i]'hi).key).data.size +
            ABI.maxPermittedDataIncrease.toNat := by
      intro w hw
      simp only [List.mem_cons, List.mem_map, List.mem_range] at hw
      rcases hw with rfl | ⟨i, hi, rfl⟩
      · exact ⟨0, by simp [ms'], Or.inl rfl, rfl,
          le_size_add_pad (n := IncentiveConfig.size.toNat) (by decide)⟩
      · refine ⟨3 + i, by
          dsimp only [ms']
          omega, Or.inr ?_, rfl,
          le_size_add_pad (n := IncentiveTarget.size.toNat) (by decide)⟩
        exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
    have hHdr0 := slot_hdr_kept_of_data_writesOnly S hLive hWOPost
      (DirtyKeys := fun k => k = cfg.key ∨ k ∈ targets) hInW (j := 0) (by simp)
      hCfgWr (by simp [hCfgSz])
    have hCfgPost : cfgOf (commitTx c ms' sg post) cfg.key =
        IncentiveConfig.read post
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) 0)) :=
      hHdr0.2.2.2.cfg (hHdr0.2.2.1.trans hCfgSz)
    have hFr (k : Pubkey) := commitTx_frame_full (DirtyKeys := fun k => k = cfg.key ∨ k ∈ targets)
      S.bounds hLive (mem_eq_of_data_writesOnly S hWOPost
        (DirtyKeys := fun k => k = cfg.key ∨ k ∈ targets) hInW).1 (k := k)
    have hKeyNe : ∀ (a b : Nat) (ha : a < ms'.length) (hb : b < ms'.length),
        a ≠ b → (ms'[a]'ha).key ≠ (ms'[b]'hb).key := by
      have hPw := List.pairwise_iff_getElem.mp S.keys
      intro a b ha hb hne
      have ha' : a < (ms'.map TxAccMeta.key).length := by simp [ha]
      have hb' : b < (ms'.map TxAccMeta.key).length := by simp [hb]
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact by simpa only [List.getElem_map] using hPw a b ha' hb' hlt
      · exact Ne.symm (by simpa only [List.getElem_map] using hPw b a hb' ha' hgt)
    have hTgtNd : targets.Nodup := by
      unfold List.Nodup
      dsimp only [targets]
      rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ (List.nodup_finRange initCnt.toUInt64.toNat)
      intro a b hab
      exact hKeyNe (3 + a.val) (3 + b.val) (by
        have := a.isLt
        dsimp only [ms']
        omega) (by
        have := b.isLt
        dsimp only [ms']
        omega) (fun h => hab (Fin.ext (by omega)))
    have hTgtNe0 : ∀ tk ∈ targets, tk ≠ cfg.key := by
      intro tk htk
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp htk
      exact hKeyNe (3 + i.val) 0 (by
        have := i.isLt
        dsimp only [ms']
        omega) (by simp [ms']) (by omega)
    have hTgtPost : ∀ (i : Fin initCnt.toUInt64.toNat),
        let tk := (ms'[3 + i.val]'(by
          have := i.isLt
          dsimp only [ms']
          omega)).key
        (tgtOf c tk).magic = 0 ∧
        ((commitTx c ms' sg post).accts tk).isSome ∧
        ((commitTx c ms' sg post).acctOrEmpty tk).owner = pid ∧
        ((commitTx c ms' sg post).acctOrEmpty tk).data.size = 144 ∧
        (tgtOf (commitTx c ms' sg post) tk).magic = INC_TARGET_MAGIC ∧
        (tgtOf (commitTx c ms' sg post) tk).cfg = cfg.key ∧
        tgtBound (tgtOf (commitTx c ms' sg post) tk) =
          (IncentiveTarget.read post
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) (3 + i.val)))).activeWeight.toNat := by
      intro i
      obtain ⟨hOwnI, hSzI, hWrI, hMag0I, hMagI, hCfgI, hPWI, hPAI⟩ := hTgtsP i.val i.isLt (by
        have := i.isLt
        omega)
      have hHdrI := slot_hdr_kept_of_data_writesOnly S hLive hWOPost
        (DirtyKeys := fun k => k = cfg.key ∨ k ∈ targets) hInW (j := 3 + i.val) (by
          have := i.isLt
          omega) hWrI (by omega)
      have hTI : tgtOf (commitTx c ms' sg post) (ms'[3 + i.val]'(by
          have := i.isLt
          dsimp only [ms']
          omega)).key =
          IncentiveTarget.read post
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) (3 + i.val))) :=
        hHdrI.2.2.2.target (hHdrI.2.2.1.trans hSzI)
      refine ⟨hMag0I, hHdrI.1, hHdrI.2.1.trans hOwnI, hHdrI.2.2.1.trans hSzI, ?_, ?_, ?_⟩
      · rw [hTI]
        exact hMagI
      · rw [hTI]
        exact hCfgI
      · rw [hTI]
        dsimp only [ms']
        unfold tgtBound targetWeightBound
        simp only [hPAI, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hSumTgt : (targets.map fun tk => tgtBound (tgtOf (commitTx c ms' sg post) tk)).sum =
        (cfgOf (commitTx c ms' sg post) cfg.key).weightReserve.toNat := by
      rw [hCfgPost, ← hSumP]
      dsimp only [targets]
      rw [List.map_map]
      have hFinRange : (List.finRange initCnt.toUInt64.toNat).map (fun i =>
          tgtBound (tgtOf (commitTx c ms' sg post) (ms'[3 + i.val]'(by
            have := i.isLt
            dsimp only [ms']
            omega)).key)) =
          (List.finRange initCnt.toUInt64.toNat).map (fun i =>
            (IncentiveTarget.read post
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) (3 + i.val)))).activeWeight.toNat) :=
        List.map_congr_left fun i _ => (hTgtPost i).2.2.2.2.2.2
      have hMapEq : (List.finRange initCnt.toUInt64.toNat).map (fun i =>
          (IncentiveTarget.read post
            (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) (3 + i.val)))).activeWeight.toNat) =
          (List.range initCnt.toUInt64.toNat).map (fun i =>
            (IncentiveTarget.read post
              (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c ms' sg) (3 + i)))).activeWeight.toNat) :=
        List.ext_getElem (by simp) fun i hi _ => by simp
      congr 1
      exact hFinRange.trans hMapEq
    obtain ⟨_, _, _, _, _, _, hInitP, _, hTermP, hEpP, hGenP, _, _⟩ := hFrzP
    refine ⟨cfg, mint, tokProg, rest, targets, rfl, hIx113', hCfgOwn, hCfgSz, hCfgMag0, ?_⟩
    dsimp only
    rw [hRunEq]
    refine ⟨hHdr0.1, hHdr0.2.1.trans hCfgOwn, hHdr0.2.2.1.trans hCfgSz,
      ?_, ?_, ?_, ?_, ?_,
      hTgtNd, hTgtNe0, ?_, ?_, fun k hk hnt => hFr k (fun h => h.elim hk hnt)⟩
    · rw [hCfgPost]
      exact hMagP.trans hMag1
    · rw [hCfgPost, hEpP]
      exact hEp1
    · rw [hCfgPost, hInitP, hTermP]
      exact hInitLe1
    · rw [hCfgPost, hGenP]
      exact hGen1
    · rw [hCfgPost]
      exact hResLeP
    · intro tk htk
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp htk
      have hP := hTgtPost i
      exact ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩
    · rw [hSumTgt]
      exact Nat.le_refl _
  · simp only [hGt, ↓reduceIte] at hBranch
    have hPostEq : post = s1 := ((pure_ok_iff ..).mp hBranch).2
    subst post
    have hSpS0 : (serializeTx c (cfg :: mint :: tokProg :: rest) sg ix pid).stackSp.toNat =
        STACK_MEM_HI.toNat := rfl
    have h144 : 144 ≤ STACK_MEM_HI.toNat := by decide
    have hHdr0 := slot_hdr_kept_of_data_writesOnly S hLive hWO1
      (DirtyKeys := fun k => k = cfg.key)
      (fun w hw => by
        simp only [List.mem_singleton] at hw
        rw [hw]
        dsimp only
        exact ⟨0, by simp, rfl, rfl, le_size_add_pad (by decide)⟩)
      (j := 0) (by simp) hCfgWr (by simp [hCfgSz])
    have hCfgPost : cfgOf (commitTx c (cfg :: mint :: tokProg :: rest) sg s1) cfg.key =
        IncentiveConfig.read s1
          (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (cfg :: mint :: tokProg :: rest) sg) 0)) :=
      hHdr0.2.2.2.cfg (hHdr0.2.2.1.trans hCfgSz)
    have hFr (k : Pubkey) := commitTx_frame_full (DirtyKeys := fun k => k = cfg.key) S.bounds hLive
      (mem_eq_of_data_writesOnly S hWO1 (DirtyKeys := fun k => k = cfg.key)
        (fun w hw => by
          simp only [List.mem_singleton] at hw
          rw [hw]
          dsimp only
          exact ⟨0, by simp, rfl, rfl, le_size_add_pad (by decide)⟩)).1 (k := k)
    refine ⟨cfg, mint, tokProg, rest, [], rfl, hIx113', hCfgOwn, hCfgSz, hCfgMag0, ?_⟩
    dsimp only
    rw [hRunEq]
    refine ⟨hHdr0.1, hHdr0.2.1.trans hCfgOwn, hHdr0.2.2.1.trans hCfgSz,
      ?_, ?_, ?_, ?_, ?_,
      List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h),
      by exact Nat.zero_le _, fun k hk _ => hFr k hk⟩
    · rw [hCfgPost]
      exact hMag1
    · rw [hCfgPost]
      exact hEp1
    · rw [hCfgPost]
      exact hInitLe1
    · rw [hCfgPost]
      exact hGen1
    · rw [hCfgPost, hRes1]
      exact Nat.zero_le _

end Percolator.Incentives.Proofs
