import Percolator.Verify.ChainLift
import Percolator.Verify.ChainOp12Swap

/-! # Target-Tx Preservation for Op 12 (`Liquidate`)
Proves `targetTx_op12_ok` on `serializeTx` → `commitTx` under `defaultCpiHandler`
(both `mode = 0` backstop/ADL and `mode = 1` liquidator takeover; strictly pure kernel Lean). -/

namespace Percolator.Verify.ChainTargetOp12

open LeanSVM LeanSVM.Verify Percolator Percolator.Verify
open Percolator.Verify.ChainCpi Percolator.Verify.ChainSplCpi Percolator.Verify.ChainSplLaws
open Percolator.Verify.ChainOpSwap Percolator.Verify.ChainOpFrames Percolator.Verify.ChainOp12Swap
open Percolator.Verify.ChainCommit Percolator.Verify.ChainLift

private theorem op12_dex_writable {input : Ptr} {s s' : SvmState}
    (hCall : Program.handleLiquidate input s = .ok () s') :
    ∃ (n : UInt64) (dex mkt pfl lt mint vp tp : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
      AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok pfl s ∧
      AccountView.nextCursor pfl s = .ok lt s ∧ AccountView.nextCursor lt s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok vp s ∧ AccountView.nextCursor vp s = .ok tp s ∧
      s.mem dex = ABI.nonDupMarker ∧ s.mem mkt = ABI.nonDupMarker ∧ s.mem pfl = ABI.nonDupMarker ∧
      s.mem lt = ABI.nonDupMarker ∧ s.mem vp = ABI.nonDupMarker ∧ s.mem tp = ABI.nonDupMarker ∧
      s.mem (dex + ABI.accIsWritableOffset) ≠ 0 := by
  unfold Program.handleLiquidate at hCall
  obtain ⟨⟨n, dex, ix, progId⟩, s0, h0, k⟩ := bind_ok_elim hCall; have _ := UserSecurity.parseIxOnly_ok_pure h0; subst s0
  obtain ⟨_, s1, h1, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h1; subst s1
  obtain ⟨mkt, s2, h2, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h2; subst s2; obtain ⟨pfl, s3, h3, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h3; subst s3
  obtain ⟨lt, s4, h4, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h4; subst s4; obtain ⟨mint, s5, h5, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h5; subst s5
  obtain ⟨vp, s6, h6, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h6; subst s6; obtain ⟨tp, s7, h7, k⟩ := bind_ok_elim k; have _ := UserSecurity.nextCursor_ok_pure h7; subst s7
  obtain ⟨_, s8, h8, k⟩ := bind_ok_elim k; have ⟨d0, _⟩ := perc_requireNonDup_ok h8; subst s8; obtain ⟨_, s9, h9, k⟩ := bind_ok_elim k; have ⟨d1, _⟩ := perc_requireNonDup_ok h9; subst s9
  obtain ⟨_, s10, h10, k⟩ := bind_ok_elim k; have ⟨d2, _⟩ := perc_requireNonDup_ok h10; subst s10; obtain ⟨_, s11, h11, k⟩ := bind_ok_elim k; have ⟨d3, _⟩ := perc_requireNonDup_ok h11; subst s11
  obtain ⟨_, s12, h12, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := perc_requireNonDup_ok h12; subst s12; obtain ⟨_, s13, h13, k⟩ := bind_ok_elim k; have ⟨d5, _⟩ := perc_requireNonDup_ok h13; subst s13
  obtain ⟨_, s14, h14, k⟩ := bind_ok_elim k; have ⟨d6, _⟩ := perc_requireNonDup_ok h14; subst s14; obtain ⟨_, s15, h15, k⟩ := bind_ok_elim k; have _ := UserSecurity.loadOptU8_ok_pure h15; subst s15
  obtain ⟨_, s16, h16, k⟩ := bind_ok_elim k; have ⟨_, _⟩ := UserSecurity.require_ok_elim h16; subst s16; obtain ⟨_, s17, h17, k⟩ := bind_ok_elim k; have _ := UserSecurity.loadOptU64_ok_pure h17; subst s17
  obtain ⟨_, s18, h18, _⟩ := bind_ok_elim k; have ⟨hDWrt, _⟩ := requireWritable_mem_ne_zero h18
  exact ⟨n, dex, mkt, pfl, lt, mint, vp, tp, ix, progId, h0, h2, h3, h4, h5, h6, h7, d0, d1, d2, d3, d5, d6, hDWrt⟩

/-- **Op 12 (`Liquidate`)** on `serializeTx` → `commitTx` under `defaultCpiHandler`. -/
theorem targetTx_op12_ok
    (df : DeploymentFacts) {vaultBump : UInt8}
    (tcb : PercolatorTCB df.percProgId df.dexKey df.vaultPdaKey vaultBump)
    (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
    (sPost : SvmState) {u pKey mKey rKey : Pubkey}
    (hNotSig : u ∉ signers)
    (hVaultNotSig : df.vaultPdaKey ∉ signers)
    (hB : AgaveTxBounds c metas signers ix)
    (hInv : ChainWatchInv df u pKey mKey rKey c)
    (hCall : Program.handleLiquidate ACC_MEM_LO (serializeTx c metas signers ix df.percProgId) = .ok () sPost) :
    ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost) := by
  let sPre := serializeTx c metas signers ix df.percProgId
  have hRes := serializeTx_resets_runtime c metas signers ix df.percProgId
  obtain ⟨n, dex, mkt, pfl, liqTok, vaultPda, ixS, progPtr, mLiqPfl, h0,
    hRD, hRM, hRP, hRLT, hRV, ndD, ndM, ndP, ndLT, ndV,
    hDLen, hMLen, hMMagPre, hPLen, hMktDex, hPflDex, hVpLink, hLPInfo, hM1Info, hSwap, hNoCpiOrCpi⟩ :=
    op12_swap_or_general hRes.2.2.1 (by rw [hRes.1]; decide) (by rw [hRes.1]; decide)
      (serializeTx_txSlotsWellFormed c metas signers ix df.percProgId hB) (serializeTx_slotDisj c metas signers ix df.percProgId hB) hCall
  obtain ⟨jd, hjd, hDEq, _, hndDFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRD; obtain ⟨jm, hjm, hMEq, _, hndMFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRM
  obtain ⟨jp, hjp, hPEq, _, hndPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRP; obtain ⟨jlt, hjlt, hLTEq, _, hndLTFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLT
  obtain ⟨jv, hjv, hVEq, _, hndVFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRV
  have hndD := hndDFn ndD; have hndM := hndMFn ndM; have hndP := hndPFn ndP; have hndLT := hndLTFn ndLT; have hndV := hndVFn ndV
  subst hDEq; subst hMEq; subst hPEq; subst hLTEq; subst hVEq
  have mkInfo := fun {j} hj hnd => slotInfo c metas signers ix df.percProgId hB (j := j) hj hnd
  have mkSz := fun {j} hj hnd {sz} h => slot_size_eq_of_readU64 c metas signers ix df.percProgId hB (j := j) hj hnd (sz := sz) h
  have mkDisj := fun {i j} hi hj hne hI hJ x h1 h2 => slot_disj_other_nonDup c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hne hI hJ x h1 h2
  have mkBuf := fun {j} hj hnd sz h => serializeTx_nonDup_validAccBuf c metas signers ix df.percProgId hB (j := j) hj hnd (sz := sz) h
  have mkHdrD := fun {i j} hi hj hI hJ {sz} h => slot_hdrDisj_any c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hI hJ (sz := sz) h
  have mkKeyD := fun {i j} hi hj hI hJ {sz} h => slot_keyDisj_any c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hI hJ (sz := sz) h
  have mkDataD := fun {i j} hi hj hne hI hJ {s1 s2} h1 h2 => slot_disj_data_pair c metas signers ix df.percProgId hB (i := i) (j := j) hi hj hne hI hJ (li := s1) (lj := s2) h1 h2
  have mkHdrNF := fun {j k} hj hk hJ hK {x} hx off len hf => slot_hdr_not_in_field_span c metas signers ix df.percProgId hB (j := j) (k := k) hj hk hJ hK (x := x) hx off len hf
  have mkDataNF := fun {j k} hj hk hne hJ hK {x} hx off len hf => slot_data_not_in_other_field_span c metas signers ix df.percProgId hB (j := j) (k := k) hj hk hne hJ hK (x := x) hx off len hf
  have mkHdr0 := fun {j k} (hj : j < metas.length) (hk : k < metas.length) hJ hK {x} hx (len : UInt64) (hf : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) =>
    by have h := mkHdrNF hj hk hJ hK (x := x) hx 0 len (by simpa using hf); rwa [u64_add_0] at h
  have mkData0 := fun {j k} (hj : j < metas.length) (hk : k < metas.length) (hne : j ≠ k) hJ hK {x} hx (len : UInt64) (hf : len.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size) =>
    by have h := mkDataNF hj hk hne hJ hK (x := x) hx 0 len (by simpa using hf); rwa [u64_add_0] at h
  have hDSz := mkSz hjd hndD hDLen; have hMSz := mkSz hjm hndM hMLen; have hPSz := mkSz hjp hndP hPLen
  have hInv0 := hInv; obtain ⟨hDex0, hUsr0, hMkt0, hRec0, hRew0⟩ := hInv
  have hAcctEq := fun {k : Pubkey} {a : ChainAcct} (hC : c.accts k = some a) {j} {hj : j < metas.length} (hkj : (metas[j]'hj).key = k) => (by unfold Chain.acctOrEmpty; rw [hkj, hC] : c.acctOrEmpty (metas[j]'hj).key = a)
  have hSzDisj := fun {k : Pubkey} {a : ChainAcct} (hC : c.accts k = some a) {j} {hj : j < metas.length} (hkj : (metas[j]'hj).key = k) {n : Nat} (hA : a.data.size = n)
      {k2 : Nat} {hk2 : k2 < metas.length} {m : Nat} (hK2 : (c.acctOrEmpty (metas[k2]'hk2).key).data.size = m) (hne : m ≠ n) (heq : j = k2) => hne (by subst heq; rw [← hK2, hAcctEq hC hkj, hA])
  have hSlotPk := fun {j} (hj : j < metas.length) hnd {a : ChainAcct} (hOr : c.acctOrEmpty (metas[j]'hj).key = a) (off : UInt64) (hf : off.toNat + 32 ≤ a.data.size) => by
    have h := serializeTx_slot_readPubkey c metas signers ix df.percProgId hB hj hnd off.toNat (by rw [hOr]; exact hf); rw [hOr, UInt64.ofNat_toNat] at h; exact h
  -- Factored ONCE: `mLiqPfl` slot index, non-dup, size, and `dex` key link
  have hLPIdx : ∀ lp, mLiqPfl = some lp → ∃ (jlp : Nat) (hjlp : jlp < metas.length), ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false ∧
      lp = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp ∧ (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat ∧
      LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr lp + PflOff.dex) = LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) := fun lp hlp => by
    have ⟨hRLP, ndLP, hLPLen, hLPDex⟩ := hLPInfo lp hlp
    obtain ⟨jlp, hjlp, hLPEq, _, hndLPFn⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 hRLP
    exact ⟨jlp, hjlp, hndLPFn ndLP, hLPEq, mkSz hjlp (hndLPFn ndLP) (hLPEq ▸ hLPLen), hLPDex⟩
  let LPCheck (P : Nat → Prop) : Prop := ∀ lp, mLiqPfl = some lp → ∀ jlp (hjlp : jlp < metas.length),
    ((txAccSpecs c metas signers)[jlp]'(by rw [txAccSpecs_length]; exact hjlp)).isDup = false →
    lp = accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp → (c.acctOrEmpty (metas[jlp]'hjlp).key).data.size = PflOff.size.toNat →
    LeanSVM.Verify.readPubkey sPre (AccountView.dataPtr lp + PflOff.dex) = LeanSVM.Verify.readPubkey sPre (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) → P jlp
  have hPtrNe := fun {i j} (hi : i < metas.length) (hj : j < metas.length) hI hJ (hne : i ≠ j)
      (h : accPtr ACC_MEM_LO (txAccSpecs c metas signers) i = accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) => by
    have h1 := (mkInfo hi hI).2.2.2.1; rw [h, (mkInfo hj hJ).2.2.2.1] at h1; exact txAccSpecs_nonDup_key_ne c metas signers hi hj hne hI hJ h1.symm
  have hNotData : ∀ {j k} (hj : j < metas.length) (hk : k < metas.length),
      ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false → ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false →
      ∀ (x : UInt64), (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
      (j ≠ k ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
      ∀ {m : Nat}, m ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) m x :=
    fun {j k} hj hk hJ hK x hx1 hx2 hCond {m} _ hin => by
      rcases hCond with hne | hhdr
      · have h' := (mkDisj hj hk hne hJ hK x hx1 hx2).1; unfold inSpanNat at hin h'; omega
      · by_cases hjk : j = k
        · subst hjk; have hI := mkInfo hj hJ; have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega); unfold inSpanNat at hin; rw [hPD] at hin; omega
        · have h' := (mkDisj hj hk hjk hJ hK x hx1 hx2).1; unfold inSpanNat at hin h'; omega
  have hFrameSlot : ∀ {j} (hj : j < metas.length), ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false →
      ∀ (x : UInt64), (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat →
      x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size →
      (j ≠ jd ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) → ¬ inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm)) 352 x →
      (j ≠ jp ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) → LPCheck (fun jlp => j ≠ jlp ∨ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88) →
      (LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
       LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId → j ≠ jv ∧ j ≠ jlt) →
      sPost.mem x = sPre.mem x := fun hj hnd x hx1 hx2 hD hM hP hLP hSpl => by
    have hLo : ACC_MEM_LO.toNat ≤ x.toNat := Nat.le_trans (mkInfo hj hnd).1 hx1
    have hND := hNotData hj hjd hnd hndD x hx1 hx2 hD (Nat.le_of_eq hDSz.symm); have hNP := hNotData hj hjp hnd hndP x hx1 hx2 hP (Nat.le_of_eq hPSz.symm)
    have hNLP : ∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x := fun lp hlp => by
      obtain ⟨jlp, hjlp, hndLP, hEq, hLPSz, hLPDex⟩ := hLPIdx lp hlp
      rw [hEq]; exact hNotData hj hjlp hnd hndLP x hx1 hx2 (hLP lp hlp jlp hjlp hndLP hEq hLPSz hLPDex) (Nat.le_of_eq hLPSz.symm)
    rcases hNoCpiOrCpi with hNo | ⟨hVpO, hLTO, hVpP, hLTP, _, hCpiFr, _⟩
    · exact hNo x hLo hND hM hNP hNLP
    · have ⟨hNV, hNLT⟩ := hSpl hVpO hLTO hVpP hLTP
      exact hCpiFr x hLo hND hM hNP hNLP (mkDisj hj hjv hNV hnd hndV x hx1 hx2).2.2.1 (mkDisj hj hjlt hNLT hnd hndLT x hx1 hx2).2.2.1
  -- `ChainDexMktRewBpsLe` holds UNIVERSALLY for BOTH Branch A and Branch B!
  have hRewOut : ChainDexMktRewBpsLe df (commitTx c metas signers sPost) :=
    commitTx_dexMktRewBpsLe_of_slots df c metas signers sPost hRew0 fun k j hj hkj hnd hWrt hOwn hSz hMag => by
      have hSplNe : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
          LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId →
          LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv)) = splTokenProgId →
          LeanSVM.Verify.readPubkey sPost (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt)) = splTokenProgId → j ≠ jv ∧ j ≠ jlt :=
        fun _ _ hVpP hLTP => ⟨fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hVpP hOwn, fun h => by subst h; exact spl_slot_not_perc_mkt df c metas signers sPost hj hLTP hOwn⟩
      have hStep := fun x hx => by
        have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx
        exact hFrameSlot hj hnd x (by omega) (by omega) (Or.inr hb.2.2.1) (hNotData hj hjm hnd hndM x (by omega) (by omega) (Or.inr hb.2.2.1) (by rw [hMSz]; decide)) (Or.inr hb.2.2.1) (fun _ _ _ _ _ _ _ _ => Or.inr hb.2.2.1) hSplNe
      have hHdrJ : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧
          (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x) := ⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩
      have hJSz : (c.acctOrEmpty (metas[j]'hj).key).data.size = MktOff.size.toNat := Classical.byContradiction fun hne => slot_size_ne_mkt_not_mkt c metas signers ix df.percProgId sPost hB hj hnd hHdrJ.2 hne hSz
      have hNeD : j ≠ jd := (fun h => by subst h; rw [hDSz] at hJSz; exact absurd hJSz (by decide)); have hNeP : j ≠ jp := (fun h => by subst h; rw [hPSz] at hJSz; exact absurd hJSz (by decide))
      have hNeLP : ∀ {P : Prop}, LPCheck (fun jlp => j ≠ jlp ∨ P) := fun _ _ _ _ _ _ hLPSz _ => Or.inl fun h => by subst h; rw [hJSz] at hLPSz; exact absurd hLPSz (by decide)
      by_cases hM : j = jm
      · subst hM; have hI := mkInfo hj hnd; have hPDm := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
        have h352 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + MktOff.rewardBps).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 352 := by
          rw [u64_add_toNat_noWrap (by rw [hPDm]; have : MktOff.rewardBps.toNat = 352 := rfl; have : MktOff.size.toNat = 416 := rfl; omega), hPDm]; rfl
        have hRewEq := readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h352]; have : MktOff.size.toNat = 416 := rfl; omega) fun x hx => by
          unfold inSpan at hx; rw [h352] at hx; have : (8 : UInt64).toNat = 8 := rfl; have : MktOff.size.toNat = 416 := rfl
          exact hFrameSlot hj hnd x (by omega) (by rw [hJSz]; omega) (Or.inl hNeD) (fun hin => by unfold inSpanNat at hin; rw [hPDm] at hin; omega) (Or.inl hNeP) hNeLP hSplNe
        exact mkt_slot_rewBps_preserved df c metas signers ix sPost hB hRew0 hj hkj hnd hWrt hJSz hHdrJ.1 hHdrJ.2 hMMagPre hRewEq hOwn
      · exact slot_unchanged_preserves_rewBps df c metas signers ix sPost hB hRew0 k j hj hkj hnd ⟨hHdrJ.1, hHdrJ.2, fun x hx => by
          have hb := (slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x (by rw [hkj]; exact hx)
          exact hFrameSlot hj hnd x (by omega) hb.2.2.1 (Or.inl hNeD) (hNotData hj hjm hnd hndM x (by omega) hb.2.2.1 (Or.inl hM) (by rw [hMSz]; decide)) (Or.inl hNeP) hNeLP hSplNe⟩ hOwn hSz hMag
  have hPercUnch : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → old.owner = df.percProgId →
      (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd ∧ j ≠ jm ∧ j ≠ jp ∧ LPCheck (fun jlp => j ≠ jlp)) →
      ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hOwn hNe4 => by
    obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
      have ⟨hNeD, hNeM, hNeP, hNeLP⟩ := hNe4 j hj hkj
      have hOwnPre : LeanSVM.Verify.readPubkey sPre (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) = df.percProgId := by rw [(mkInfo hj hnd).2.2.2.2.1, hAcctEq hOld hkj, hOwn]
      have hMem := fun x hx1 hx2 => hFrameSlot hj hnd x hx1 hx2 (Or.inl hNeD) (hNotData hj hjm hnd hndM x hx1 hx2 (Or.inl hNeM) (by rw [hMSz]; decide))
        (Or.inl hNeP) (fun lp hlp jlp hjlp hndLP hEq hLPSz hLPD => Or.inl (hNeLP lp hlp jlp hjlp hndLP hEq hLPSz hLPD))
        fun hVpO hLTO _ _ => ⟨fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hVpO), fun h => by subst h; exact df.percProgNeSpl (hOwnPre.symm.trans hLTO)⟩
      have hNB := slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd
      exact ⟨fun x hx => have hb := hNB.1 x (Or.inl hx); hMem x (by omega) (by omega), fun x hx => have hb := hNB.1 x (Or.inr hx); hMem x (by omega) (by omega),
             fun x hx => have hb := hNB.2 x (by rw [hAcctEq hOld hkj]; exact hx); hMem x (by omega) hb.2.2.1⟩
    exact ⟨a', hA', hO, hD⟩
  -- `rKey` is ALWAYS untouched (`88 ≠ 208, 416, 976`)!
  have ⟨hRecPost, hRecShEq⟩ := chainInsReceipt_of_unchanged (c' := commitTx c metas signers sPost) hRec0 fun rA hRAcc => by
    obtain ⟨_, h2, hROwn, hRSz0, _, _, _⟩ := hRec0; rw [hRAcc] at h2; cases h2
    exact hPercUnch rKey rA hRAcc hROwn fun j hj hkj => ⟨hSzDisj hRAcc hkj hRSz0 hDSz (by decide), hSzDisj hRAcc hkj hRSz0 hMSz (by decide),
      hSzDisj hRAcc hkj hRSz0 hPSz (by decide), fun _ _ _ _ _ _ hLPSz _ => hSzDisj hRAcc hkj hRSz0 hLPSz (by decide)⟩
  by_cases hDexEq : (metas[jd]'hjd).key = df.dexKey
  · -- BRANCH A: Real DEX `df.dexKey` → swap to `safeSplCpiHandler`, apply `compiled_op12_liquidate_spec_ext`!
    obtain ⟨hVpKey, hVSz, hVpNat0, hVpOwn32, hVpDel72⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv hndD hndV hDexEq hVpLink
    have hId := mkInfo hjd hndD
    have hSwapCall := hSwap df.dexKey df.vaultPdaKey (hId.2.2.2.1.trans hDexEq) hVpNat0 hVpOwn32 hVpDel72
      (hPtrNe hjv hjd hndV hndD fun h => by subst h; rw [hVSz] at hDSz; exact absurd hDSz (by decide))
      (hPtrNe hjv hjm hndV hndM fun h => by subst h; rw [hVSz] at hMSz; exact absurd hMSz (by decide))
      (hPtrNe hjv hjp hndV hndP fun h => by subst h; rw [hVSz] at hPSz; exact absurd hPSz (by decide))
    obtain ⟨n', dex', mkt', pfl', lt', mint', vp', tp', ix', pid', mode, liqFee, hP0', hn7',
      hN1, hN2, hN3, hN4, hN5, hN6, hModeLe, hModeEq, _, _, _, _, hMLen', _, _, hPLen', _, _, _, _, hVpLink', hLTNeVpK, hBody⟩ :=
      UserSecurity.compiled_op12_liquidate_spec_ext (safeSplLaw df.dexKey df.vaultPdaKey) (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hSwapCall
    have hCpi0 := fun {α : Type} {m : SolanaM α} (hCfs : CpiFreeSpec (fun _ => False) 0 m) {v : α}
        (h : m { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey } = .ok v { sPre with cpiHandler := safeSplCpiHandler df.dexKey df.vaultPdaKey }) => by
      have h1 := hCfs.1 defaultCpiHandler _ _ v h; rwa [with_cpi_default hRes.2.2.1] at h1
    have hP0s := hCpi0 (cfs_parseIxOnly ACC_MEM_LO) hP0'; rw [h0] at hP0s; cases hP0s
    have hN1s := hCpi0 (cfs_nextCursor _) hN1; have hN2s := hCpi0 (cfs_nextCursor _) hN2; have hN3s := hCpi0 (cfs_nextCursor _) hN3
    have hN4s := hCpi0 (cfs_nextCursor _) hN4; have hN5s := hCpi0 (cfs_nextCursor _) hN5; have hN6s := hCpi0 (cfs_nextCursor _) hN6
    obtain ⟨n2, d2, m2, p2, lt2, mi2, vp2, tp2, ix2, pid2, hP0b, hN1b, hN2b, hN3b, hN4b, hN5b, hN6b, _, ndM', ndP', ndLT', ndV', ndT', hDWrtM⟩ := op12_dex_writable hCall
    rw [h0] at hP0b; cases hP0b; rw [hN1s] at hN1b; cases hN1b; rw [hN2s] at hN2b; cases hN2b; rw [hN3s] at hN3b; cases hN3b
    rw [hN4s] at hN4b; cases hN4b; rw [hN5s] at hN5b; cases hN5b; rw [hN6s] at hN6b; cases hN6b
    have r1 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre 1 mkt' := .next .zero hN1s
    have r2 := UserSecurity.CursorReachableN.next r1 hN2s; have r3 := UserSecurity.CursorReachableN.next r2 hN3s
    have r5 := UserSecurity.CursorReachableN.next (.next r3 hN4s) hN5s; have r6 := UserSecurity.CursorReachableN.next r5 hN6s
    obtain ⟨jm', hjm', hMEq', _, hndMFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨1, by omega, r1⟩; obtain ⟨jp', hjp', hPEq', _, hndPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨2, by omega, r2⟩
    obtain ⟨jlt', hjlt', hLTEq', _, hndLTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨3, by omega, r3⟩; obtain ⟨jv', hjv', hVEq', _, hndVFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨5, by omega, r5⟩
    obtain ⟨jt', hjt', hTEq', _, hndTFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨6, by omega, r6⟩
    have hndM' := hndMFn' ndM'; have hndP' := hndPFn' ndP'; have hndLT' := hndLTFn' ndLT'; have hndV' := hndVFn' ndV'; have hndT' := hndTFn' ndT'
    subst hMEq'; subst hPEq'; subst hLTEq'; subst hVEq'; subst hTEq'
    rw [readU64_with_cpi] at hMLen' hPLen'; simp only [user_readPubkey_with_cpi] at hVpLink' hLTNeVpK
    have hMSz' := mkSz hjm' hndM' hMLen'; have hPSz' := mkSz hjp' hndP' hPLen'
    obtain ⟨hVpKey', hVSz', _, _, _⟩ := spl_slot_info_of_chainDex df c metas signers ix hB hDex0 hjd hjv' hndD hndV' hDexEq (readPubkey_eq_of_user hVpLink')
    have hDNeV : jd ≠ jv' := (fun h => by subst h; rw [hDSz] at hVSz'; exact absurd hVSz' (by decide)); have hMNeV : jm' ≠ jv' := (fun h => by subst h; rw [hMSz'] at hVSz'; exact absurd hVSz' (by decide))
    have hPNeV : jp' ≠ jv' := (fun h => by subst h; rw [hPSz'] at hVSz'; exact absurd hVSz' (by decide)); have hLTNeV : jlt' ≠ jv' := (fun h => by subst h; exact hLTNeVpK rfl)
    have hPosOf : liqFee ≠ 0 → liqFee > 0 := fun hf0 => UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hf0 (UInt64.toNat_inj.mp h))
    have hPflNeP : (metas[jp']'hjp').key ≠ pKey := fun hEq => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, sl, hP01, hN11, hN21, _, _, _, _, _, _, _, _, _, _, _, hSlLt, hActFn⟩ :=
        T2.op12_liquidate_outflow_authorized (by rw [hRes.1]; decide) (by rw [hRes.1]; decide) hCall
      rw [h0] at hP01; cases hP01; rw [hN1s] at hN11; cases hN11; rw [hN2s] at hN21; cases hN21
      have hIm' := mkInfo hjm' hndM'; have hIp' := mkInfo hjp' hndP'; have hStLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hPDm' := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm') (by omega); have hPDp' := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega)
      exact (hActFn (by rw [hPDm']; omega) (by rw [hPDm']; rw [hMSz'] at hIm'; omega) (by rw [hPDp']; omega) (by rw [hPDp']; rw [hPSz'] at hIp'; omega)).1
        (idle_pfl_no_active_leg df c metas signers ix hB hUsr0 hjp' hEq hndP' sl hSlLt)
    have mkH3 := fun {j} (hj : j < metas.length) hnd => And.intro (mkHdrD hj hjd hnd hndD (Nat.le_of_eq hDSz.symm)) (And.intro (mkHdrD hj hjm' hnd hndM' (Nat.le_of_eq hMSz'.symm)) (mkHdrD hj hjp' hnd hndP' (Nat.le_of_eq hPSz'.symm)))
    have ⟨hTokAcc, hBody2⟩ := hBody (vl1_of_eq c metas signers ix df.percProgId hB hjd hjm' hjp' hndD hndM' hndP' hDSz hMSz' hPSz') (mkBuf hjt' hndT' 0 (Nat.zero_le _))
      (mkKeyD hjt' hjd hndT' hndD (Nat.le_of_eq hDSz.symm)) (mkKeyD hjt' hjm' hndT' hndM' (Nat.le_of_eq hMSz'.symm)) (mkKeyD hjt' hjp' hndT' hndP' (Nat.le_of_eq hPSz'.symm))
    have hLTSzOf : liqFee > 0 → (c.acctOrEmpty (metas[jlt']'hjlt').key).data.size = 165 := fun hPos => by
      have ⟨_, ⟨_, hLTSZ⟩⟩ := hTokAcc hPos (mkBuf hjv' hndV' 0 (Nat.zero_le _)) (mkBuf hjlt' hndLT' 0 (Nat.zero_le _))
        (mkH3 hjv' hndV').1 (mkH3 hjv' hndV').2.1 (mkH3 hjv' hndV').2.2 (mkH3 hjlt' hndLT').1 (mkH3 hjlt' hndLT').2.1 (mkH3 hjlt' hndLT').2.2
      rw [readU64_with_cpi] at hLTSZ; exact mkSz hjlt' hndLT' hLTSZ
    have mkHV := fun {j} (hj : j < metas.length) hnd (hPos : liqFee > 0) => And.intro (mkHdrD hj hjv' hnd hndV' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hVSz']; decide)) (mkHdrD hj hjlt' hnd hndLT' (sz := UserSecurity.SPL_TOKEN_SIZE) (by rw [hLTSzOf hPos]; decide))
    have hOp12 := hBody2 fun hPos => let hL := hLTSzOf hPos
      ⟨mkBuf hjv' hndV' UserSecurity.SPL_TOKEN_SIZE (by rw [hVSz']; decide), mkBuf hjlt' hndLT' UserSecurity.SPL_TOKEN_SIZE (by rw [hL]; decide),
       mkDataD hjd hjv' hDNeV hndD hndV' (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hVSz'.symm), mkDataD hjd hjlt' (fun h => by subst h; rw [hDSz] at hL; exact absurd hL (by decide)) hndD hndLT' (Nat.le_of_eq hDSz.symm) (Nat.le_of_eq hL.symm),
       mkDataD hjm' hjv' hMNeV hndM' hndV' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hVSz'.symm), mkDataD hjm' hjlt' (fun h => by subst h; rw [hMSz'] at hL; exact absurd hL (by decide)) hndM' hndLT' (Nat.le_of_eq hMSz'.symm) (Nat.le_of_eq hL.symm),
       mkDataD hjp' hjv' hPNeV hndP' hndV' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hVSz'.symm), mkDataD hjp' hjlt' (fun h => by subst h; rw [hPSz'] at hL; exact absurd hL (by decide)) hndP' hndLT' (Nat.le_of_eq hPSz'.symm) (Nat.le_of_eq hL.symm)⟩
    have hWrtD : metaIsWritable metas df.dexKey := by rw [← hDexEq]; exact metaIsWritable_of_slot_writable c metas signers ix df.percProgId hB hjd hndD hDWrtM
    -- UNIFIED Branch-A closer for BOTH `mode = 0` (`P_lp := True`) and `mode = 1` (`P_lp := ¬ inSpan (dataPtr jlp') PflOff.size`)!
    have hFinishA := fun (P_lp : UInt64 → Prop)
        (hFr : ∀ x, UserSecurity.ACC_MEM_LO.toNat ≤ x.toNat → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size x →
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size x → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size x → P_lp x →
          (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt') + UserSecurity.SPL_TOKEN_AMOUNT_OFF) 8 x)) → sPost.mem x = sPre.mem x)
        (hLP_hdr : ∀ (j : Nat) (hj : j < metas.length), ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false → ∀ x, (inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x ∨ inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x) → P_lp x)
        (hLP_data : ∀ (j : Nat) (hj : j < metas.length), ((txAccSpecs c metas signers)[j]'(by rw [txAccSpecs_length]; exact hj)).isDup = false → ∀ x, inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x → ((metas[j]'hj).key = df.vaultTokKey ∨ (metas[j]'hj).key = pKey ∨ (metas[j]'hj).key = mKey) → P_lp x)
        (hSplPos : liqFee > 0 → liqFee.toNat ≤ UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') ∧ UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') = UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') - liqFee.toNat)
        (hFeeLeVb : liqFee.toNat ≤ (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat)
        (hVb' : (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat = (sPre.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat - liqFee.toNat)
        (hFive' : UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) = UserSecurity.dexFiveSum sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) - liqFee.toNat)
        (hDMag' : sPost.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic) = sPre.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.magic))
        (hDVp' : UserSecurity.readPubkey sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda) = UserSecurity.readPubkey sPre (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultPda))
        (hMeta' : UserSecurity.MktMetaEq (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) sPre sPost)
        (hInsPres : UserSecurity.MktInsPres (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) sPre sPost) => by
      have hHdrAll := fun j hj hnd =>
        have hStep := fun x hx => hFr x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).1 x hx).1
          (mkHdr0 hj hjd hnd hndD hx DexOff.size (Nat.le_of_eq hDSz.symm)) (mkHdr0 hj hjm' hnd hndM' hx MktOff.size (Nat.le_of_eq hMSz'.symm))
          (mkHdr0 hj hjp' hnd hndP' hx PflOff.size (Nat.le_of_eq hPSz'.symm)) (hLP_hdr j hj hnd x hx)
          (if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨mkHdrNF hj hjv' hnd hndV' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide), mkHdrNF hj hjlt' hnd hndLT' hx UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩)
        (⟨fun x hx => hStep x (Or.inl hx), fun x hx => hStep x (Or.inr hx)⟩ : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 40) 32 x → sPost.mem x = sPre.mem x) ∧ (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j + 80) 8 x → sPost.mem x = sPre.mem x))
      have hVMem := fun x (hx : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) 165 x) (hCond : liqFee = 0 ∨ ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64) 8 x) => by
        have hx' : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) (c.acctOrEmpty (metas[jv']'hjv').key).data.size x := by rw [hVSz']; exact hx
        exact hFr x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hjv' hndV').2 x hx').1
          (mkData0 hjv' hjd hDNeV.symm hndV' hndD hx' DexOff.size (Nat.le_of_eq hDSz.symm)) (mkData0 hjv' hjm' hMNeV.symm hndV' hndM' hx' MktOff.size (Nat.le_of_eq hMSz'.symm))
          (mkData0 hjv' hjp' hPNeV.symm hndV' hndP' hx' PflOff.size (Nat.le_of_eq hPSz'.symm)) (hLP_data jv' hjv' hndV' x hx' (Or.inl hVpKey'))
          (if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨hCond.resolve_left hf0, mkDataNF hjv' hjlt' hLTNeV.symm hndV' hndLT' hx' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩)
      have ⟨hFivePre, hBackPre⟩ := dex_pre_fiveSum_and_backed df c metas signers ix hB hDex0 hjd hjv' hndD hndV' hDexEq hVpKey'
      have hBalRel : UserSecurity.dexFiveSum sPost (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) = (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ∧
          (sPost.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) + DexOff.vaultBalance)).toNat ≤ UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
        dsimp only [sPre] at hFive' hVb' hFeeLeVb hSplPos; refine ⟨by rw [hFive', hVb', hFivePre], ?_⟩
        by_cases hf0 : liqFee = 0
        · have hIv := mkInfo hjv' hndV'; have hPDv := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') (by omega)
          have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv').toNat + 88 + 64 := by rw [u64_add_toNat_noWrap (by rw [hPDv]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPDv]; rfl
          have hS0 : UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') = UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv') := by
            unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
            rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hVMem x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; rw [hPDv]; have : (8 : UInt64).toNat = 8 := rfl; omega) (Or.inl hf0)]
          have hF0 : liqFee.toNat = 0 := by rw [hf0]; rfl
          rw [hVb', hF0, Nat.sub_zero, hS0]; exact hBackPre
        · have ⟨_, hSpl'⟩ := hSplPos (hPosOf hf0); rw [hVb', hSpl']; omega
      have hDexPost := commitTx_dex_vault_pair_conserved df c metas signers ix sPost hB hDex0 hjd hjv' hndD hndV' hDexEq hVpKey' hWrtD (Or.inr (by dsimp only [sPre] at hVb'; rw [hVb']; omega))
        (hHdrAll jd hjd hndD) (hHdrAll jv' hjv' hndV') (fun x hx hNot64 => hVMem x hx (Or.inr hNot64)) hDMag' hDVp' hBalRel
      have hUnchK : ∀ (k : Pubkey) (old : ChainAcct), c.accts k = some old → (k = pKey ∨ k = mKey) →
          (∀ j (hj : j < metas.length), (metas[j]'hj).key = k → j ≠ jd ∧ j ≠ jm' ∧ j ≠ jp' ∧ j ≠ jv' ∧ (liqFee > 0 → j ≠ jlt')) →
          ∃ a', (commitTx c metas signers sPost).accts k = some a' ∧ a'.owner = old.owner ∧ a'.data = old.data := fun k old hOld hKOr hNe5 => by
        obtain ⟨a', hA', hO, hD, _⟩ := commitTx_data_unchanged_of_mem_agree c metas signers ix df.percProgId sPost k old hB hOld fun j hj hkj hnd => by
          have ⟨hNeD, hNeM, hNeP, hNeV, hNeLT⟩ := hNe5 j hj hkj
          refine ⟨(hHdrAll j hj hnd).1, (hHdrAll j hj hnd).2, fun x hx => ?_⟩
          have hx' : inSpanNat (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)) (c.acctOrEmpty (metas[j]'hj).key).data.size x := by rw [hAcctEq hOld hkj]; exact hx
          exact hFr x ((slot_nonLam_bounds c metas signers ix df.percProgId hB hj hnd).2 x hx').1
            (mkData0 hj hjd hNeD hnd hndD hx' DexOff.size (Nat.le_of_eq hDSz.symm)) (mkData0 hj hjm' hNeM hnd hndM' hx' MktOff.size (Nat.le_of_eq hMSz'.symm))
            (mkData0 hj hjp' hNeP hnd hndP' hx' PflOff.size (Nat.le_of_eq hPSz'.symm)) (hLP_data j hj hnd x hx' (Or.inr (hkj ▸ hKOr)))
            (if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨mkDataNF hj hjv' hNeV hnd hndV' hx' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hVSz']; decide), mkDataNF hj hjlt' (hNeLT (hPosOf hf0)) hnd hndLT' hx' UserSecurity.SPL_TOKEN_AMOUNT_OFF 8 (by rw [hLTSzOf (hPosOf hf0)]; decide)⟩)
        exact ⟨a', hA', hO, hD⟩
      have ⟨hUsrPost, hCapLe⟩ := chainIdleUser_of_unchanged (c' := commitTx c metas signers sPost) hUsr0 fun pA hPAcc => by
        obtain ⟨_, h2, _, hPSz0, _, _, _, _, _⟩ := hUsr0; rw [hPAcc] at h2; cases h2
        exact hUnchK pKey pA hPAcc (Or.inl rfl) fun j hj hkj => ⟨hSzDisj hPAcc hkj hPSz0 hDSz (by decide), hSzDisj hPAcc hkj hPSz0 hMSz' (by decide), fun h => by subst h; exact hPflNeP hkj,
          hSzDisj hPAcc hkj hPSz0 hVSz' (by decide), fun hPos => hSzDisj hPAcc hkj hPSz0 (hLTSzOf hPos) (by decide)⟩
      have ⟨hMktPost, hNav⟩ : ChainMktInsOk df mKey (commitTx c metas signers sPost) ∧ chainMktInsurance c mKey * chainMktTotalInsShares (commitTx c metas signers sPost) mKey ≤ chainMktInsurance (commitTx c metas signers sPost) mKey * chainMktTotalInsShares c mKey := by
        by_cases hHitM : (metas[jm']'hjm').key = mKey
        · obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, hMFb, _, hMShPos⟩ := hMkt0
          have hPreSh := serializeTx_slot_readU64 c metas signers ix df.percProgId hB hjm' hndM' MktOff.totalInsShares.toNat (by rw [hAcctEq hMAcc hHitM, hMSz0]; decide)
          have hPreFb := serializeTx_slot_readU16 c metas signers ix df.percProgId hB hjm' hndM' MktOff.maxFrontBps.toNat (by rw [hAcctEq hMAcc hHitM, hMSz0]; decide)
          rw [hAcctEq hMAcc hHitM, show UInt64.ofNat MktOff.totalInsShares.toNat = MktOff.totalInsShares from rfl] at hPreSh
          rw [hAcctEq hMAcc hHitM, show UInt64.ofNat MktOff.maxFrontBps.toNat = MktOff.maxFrontBps from rfl] at hPreFb
          exact commitTx_mkt_ins_of_nav df c metas signers ix sPost mKey hB hInv0.2.2.1 hjm' hHitM hndM' (hHdrAll jm' hjm' hndM') hMeta' hInsPres.1
            (by rw [hInsPres.2.1]; exact Nat.mul_le_mul_right _ (hInsPres.2.2 (by rw [hPreFb]; exact hMFb) (by rw [hPreSh]; exact hMShPos))) (fun _ => by rw [hInsPres.2.1, hPreSh]; exact hMShPos)
        · exact chainMktIns_of_unchanged hMkt0 fun mA hMAcc => by
            obtain ⟨_, h2, _, hMSz0, _, _, _, _, _, _⟩ := hMkt0; rw [hMAcc] at h2; cases h2
            exact hUnchK mKey mA hMAcc (Or.inr rfl) fun j hj hkj => ⟨hSzDisj hMAcc hkj hMSz0 hDSz (by decide), fun h => by subst h; exact hHitM hkj,
              hSzDisj hMAcc hkj hMSz0 hPSz' (by decide), hSzDisj hMAcc hkj hMSz0 hVSz' (by decide), fun hPos => hSzDisj hMAcc hkj hMSz0 (hLTSzOf hPos) (by decide)⟩
      exact (⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩ : ChainStepOk df u pKey mKey rKey c (commitTx c metas signers sPost))
    by_cases hm0 : mode = 0
    · -- SUB-BRANCH A1: `mode = 0` (backstop / ADL liquidation, 7 accounts)
      obtain ⟨hSplIf, _, hFeeLeVb, hVb', hFive', _, _, _, _, hDMag', _, hDVp', _, hMeta', _, hFrame', hInsPres⟩ := hOp12.1 hm0
      unfold UserSecurity.MktMetaEq at hMeta'; unfold UserSecurity.MktInsPres at hInsPres
      simp only [readU64_with_cpi, readU32_with_cpi, readU16_with_cpi, readU8_with_cpi, user_readPubkey_with_cpi, user_splBalance_with_cpi, dexFiveSum_with_cpi, mktIns_with_cpi] at hSplIf hFeeLeVb hVb' hFive' hDMag' hDVp' hMeta' hFrame' hInsPres
      exact hFinishA (fun _ => True) (fun x h1 h2 h3 h4 _ h5 => hFrame' x h1 h2 h3 h4 h5) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun hPos => ⟨(hSplIf hPos).1, (hSplIf hPos).2.1⟩) hFeeLeVb hVb' hFive' hDMag' hDVp' hMeta' hInsPres
    · -- SUB-BRANCH A2: `mode = 1` (liquidator takeover, 9 accounts: `liqPfl` & `liqOwner` signed!)
      have hM1 : mode = 1 := UInt8.toNat_inj.mp (by have hne : mode.toNat ≠ 0 := fun h => hm0 (UInt8.toNat_inj.mp h); have : (1 : UInt8).toNat = 1 := rfl; omega)
      obtain ⟨hn9, liqPfl, liqOwner, hN7, hLpHdrFn, hM1Post⟩ := hOp12.2 hM1 (mkH3 hjt' hndT').1 (mkH3 hjt' hndT').2.1 (mkH3 hjt' hndT').2.2 (mkHV hjt' hndT')
      have hN7s := hCpi0 (cfs_nextCursor _) hN7; have r7 : UserSecurity.CursorReachableN (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) sPre 7 liqPfl := .next r6 hN7s
      obtain ⟨lp0, lo0, _, r7_0, hN8_0, ndLP0, ndLO0⟩ := hM1Info (by rw [readU8_with_cpi] at hModeEq; exact hModeEq.symm.trans hM1)
      have hLpEq0 : liqPfl = lp0 := cursorReachableN_det r7 r7_0
      obtain ⟨jlp', hjlp', hLPEq', _, hndLPFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨7, by omega, r7⟩; have hndLP' := hndLPFn' (hLpEq0 ▸ ndLP0); subst hLPEq'
      have hPidInfo := parseIxOnly_progPtr_info c metas signers ix df.percProgId hB h0; have hIp' := mkInfo hjp' hndP'
      have hKeyOrPidSafe : ∀ a : UInt64, (UserSecurity.inSpan progPtr 32 a ∨ UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) 32 a ∨
          UserSecurity.inSpan (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) 32 a) →
          UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)) DexOff.size a ∧
          ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jm')) MktOff.size a ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')) PflOff.size a ∧
          (liqFee = 0 ∨ (¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jv')) UserSecurity.SPL_TOKEN_SIZE a ∧ ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlt')) UserSecurity.SPL_TOKEN_SIZE a)) := fun a hA => by
        have hLoA : UserSecurity.ACC_MEM_LO.toNat ≤ a.toNat := by
          have : UserSecurity.ACC_MEM_LO.toNat = ACC_MEM_LO.toNat := rfl
          rcases hA with h1 | h2 | h3
          · unfold UserSecurity.inSpan at h1; omega
          · have hK := keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd) (by omega); unfold UserSecurity.inSpan at h2; rw [hK] at h2; omega
          · have hK := keyPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp') (by omega); unfold UserSecurity.inSpan at h3; rw [hK] at h3; omega
        have hOne : ∀ {k} (hk : k < metas.length), ((txAccSpecs c metas signers)[k]'(by rw [txAccSpecs_length]; exact hk)).isDup = false →
            ∀ {sz : UInt64}, sz.toNat ≤ (c.acctOrEmpty (metas[k]'hk).key).data.size → ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) k)) sz a := fun {k} hk hK {sz} hSz hin => by
          rcases hA with h1 | h2 | h3
          · have hIk := mkInfo hk hK; have hDP := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) k) (by omega); have hPl := hPidInfo.2.2 k hk hK; unfold UserSecurity.inSpan at h1 hin; rw [hDP] at hin; omega
          · have hD := mkKeyD hjd hk hndD hK hSz; unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at h2 hin; omega
          · have hD := mkKeyD hjp' hk hndP' hK hSz; unfold UserSecurity.spansDisjoint at hD; unfold UserSecurity.inSpan at h3 hin; omega
        exact ⟨hLoA, hOne hjd hndD (Nat.le_of_eq hDSz.symm), hOne hjm' hndM' (Nat.le_of_eq hMSz'.symm), hOne hjp' hndP' (Nat.le_of_eq hPSz'.symm),
          if hf0 : liqFee = 0 then Or.inl hf0 else Or.inr ⟨hOne hjv' hndV' (Nat.le_of_eq hVSz'.symm), hOne hjlt' hndLT' (Nat.le_of_eq (hLTSzOf (hPosOf hf0)).symm)⟩⟩
      have hKP_p : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jp')).toNat + 32 < 2 ^ 64 := by rw [keyPtr_toNat (by omega)]; omega
      have hKP_d : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jd)).toNat + 32 < 2 ^ 64 := by rw [keyPtr_toNat (by omega)]; omega
      have ⟨hN8', hLpNeP_k, _, hLPLen'⟩ := hLpHdrFn (mkBuf hjlp' hndLP' 0 (Nat.zero_le _)) (mkH3 hjlp' hndLP').1 (mkH3 hjlp' hndLP').2.1 (mkH3 hjlp' hndLP').2.2 (mkHV hjlp' hndLP') hPidInfo.2.1 hKP_p (fun a hA => hKeyOrPidSafe a (hA.elim Or.inl (fun h => Or.inr (Or.inr h))))
      rw [readU64_with_cpi] at hLPLen'; have hLPSz' := mkSz hjlp' hndLP' hLPLen'; have hN8s := hCpi0 (cfs_nextCursor _) hN8'
      have hLoEq0 : liqOwner = lo0 := by rw [← hLpEq0] at hN8_0; rw [hN8s] at hN8_0; cases hN8_0; rfl
      obtain ⟨jlo', hjlo', hLOEq', _, hndLOFn'⟩ := serializeTx_accInTx_idx c metas signers ix df.percProgId hB h0 ⟨8, by omega, .next r7 hN8s⟩; have hndLO' := hndLOFn' (hLoEq0 ▸ ndLO0); subst hLOEq'
      obtain ⟨_, hLoSig', _, _, _, _, _, hLoOwn', hSplIf, _, hFeeLeVb, hVb', hFive', _, _, _, _, hDMag', _, hDVp', _, hMeta', _, _, hFrame', hInsPres⟩ := hM1Post
        (mkBuf hjlp' hndLP' PflOff.size (by rw [hLPSz']; decide)) (mkH3 hjlp' hndLP').1 (mkH3 hjlp' hndLP').2.1 (mkH3 hjlp' hndLP').2.2
        (mkDataD hjlp' hjd (fun h => by subst h; rw [hLPSz'] at hDSz; exact absurd hDSz (by decide)) hndLP' hndD (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hDSz.symm))
        (mkDataD hjlp' hjm' (fun h => by subst h; rw [hLPSz'] at hMSz'; exact absurd hMSz' (by decide)) hndLP' hndM' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hMSz'.symm))
        (mkDataD hjlp' hjp' (fun h => by subst h; exact hLpNeP_k rfl) hndLP' hndP' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hPSz'.symm))
        (mkBuf hjlo' hndLO' 0 (Nat.zero_le _)) (mkH3 hjlo' hndLO').1 (mkH3 hjlo' hndLO').2.1 (mkH3 hjlo' hndLO').2.2
        (fun hPos => ⟨(mkHV hjlp' hndLP' hPos).1, (mkHV hjlp' hndLP' hPos).2,
          mkDataD hjlp' hjv' (fun h => by subst h; rw [hLPSz'] at hVSz'; exact absurd hVSz' (by decide)) hndLP' hndV' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq hVSz'.symm),
          mkDataD hjlp' hjlt' (fun h => by subst h; have hL := hLTSzOf hPos; rw [hLPSz'] at hL; exact absurd hL (by decide)) hndLP' hndLT' (Nat.le_of_eq hLPSz'.symm) (Nat.le_of_eq (hLTSzOf hPos).symm),
          (mkHV hjlo' hndLO' hPos).1, (mkHV hjlo' hndLO' hPos).2⟩) hPidInfo.2.1 hKP_d hKP_p hKeyOrPidSafe
      unfold UserSecurity.MktMetaEq at hMeta'; unfold UserSecurity.MktInsPres at hInsPres
      simp only [readU64_with_cpi, readU32_with_cpi, readU16_with_cpi, readU8_with_cpi, user_readPubkey_with_cpi, user_splBalance_with_cpi, dexFiveSum_with_cpi, mktIns_with_cpi] at hLoOwn' hSplIf hFeeLeVb hVb' hFive' hDMag' hDVp' hMeta' hFrame' hInsPres
      have hLiqPflNeP : (metas[jlp']'hjlp').key ≠ pKey := fun hEq => by
        obtain ⟨pA, hPAcc, _, hPSz0, _, _, hPOwner, _, _⟩ := hUsr0; have hIlo := mkInfo hjlo' hndLO'
        exact hNotSig ((hIlo.2.2.2.1.symm.trans ((readPubkey_eq_of_user hLoOwn').trans ((hSlotPk hjlp' hndLP' (hAcctEq hPAcc hEq) PflOff.owner (by rw [hPSz0]; decide)).trans hPOwner))) ▸ hIlo.2.2.2.2.2.2.2.1.mp hLoSig')
      exact hFinishA (fun x => ¬ UserSecurity.inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) jlp')) PflOff.size x) hFrame'
        (fun j hj hnd x hx => mkHdr0 hj hjlp' hnd hndLP' hx PflOff.size (Nat.le_of_eq hLPSz'.symm))
        (fun j hj hnd x hx hK =>
          have hne : j ≠ jlp' := fun h => by
            subst h; rcases hK with h1 | h2 | h3
            · obtain ⟨_, vA, _, _, hVAcc, _, _, _, _, hVInit, _, _, _, _, _⟩ := hDex0; exact hSzDisj hVAcc h1 hVInit.2.1 hLPSz' (by decide) rfl
            · exact hLiqPflNeP h2
            · obtain ⟨mA, hMAcc, _, hMSz0, _, _, _, _, _, _⟩ := hMkt0; exact hSzDisj hMAcc h3 hMSz0 hLPSz' (by decide) rfl
          mkData0 hj hjlp' hne hnd hndLP' hx PflOff.size (Nat.le_of_eq hLPSz'.symm))
        (fun hPos => ⟨(hSplIf hPos).1, (hSplIf hPos).2.1⟩) hFeeLeVb hVb' hFive' hDMag' hDVp' hMeta' hInsPres
  · -- BRANCH B: Foreign DEX (`dex.key ≠ df.dexKey`)
    obtain ⟨dexA, vA, _, hDAcc, hVAcc, hDOwn, hDSz0, _, _, hVInit, _, _, hVNat, _, _⟩ := hDex0
    obtain ⟨pA, hPAcc, hPOwn, hPSz0, _, hPDex, _, _, _⟩ := hUsr0; obtain ⟨mA, hMAcc, hMOwn, hMSz0, _, hMDex, _, _, _, _⟩ := hMkt0; have hId := mkInfo hjd hndD
    have hMktNeM : (metas[jm]'hjm).key ≠ mKey := fun hEq => hDexEq (hId.2.2.2.1.symm.trans (hMktDex.symm.trans ((hSlotPk hjm hndM (hAcctEq hMAcc hEq) MktOff.dex (by rw [hMSz0]; decide)).trans hMDex)))
    have hPflNeP : (metas[jp]'hjp).key ≠ pKey := fun hEq => hDexEq (hId.2.2.2.1.symm.trans (hPflDex.symm.trans ((hSlotPk hjp hndP (hAcctEq hPAcc hEq) PflOff.dex (by rw [hPSz0]; decide)).trans hPDex)))
    have hDexPost := commitTx_dex_of_unchanged_and_spl_credit df c metas signers ix sPost hB hInv0.1
      (fun dA hD2 => by
        rw [hDAcc] at hD2; cases hD2
        exact hPercUnch df.dexKey dexA hDAcc hDOwn fun j hj hkj => ⟨fun h => by subst h; exact hDexEq hkj, hSzDisj hDAcc hkj hDSz0 hMSz (by decide),
          hSzDisj hDAcc hkj hDSz0 hPSz (by decide), fun _ _ _ _ _ _ hLPSz _ => hSzDisj hDAcc hkj hDSz0 hLPSz (by decide)⟩)
      fun j hj hkj hnd => by
        have hOr := hAcctEq hVAcc hkj; have hI := mkInfo hj hnd; rw [hOr, hVInit.2.1] at hI
        have hNeD := hSzDisj hVAcc hkj hVInit.2.1 hDSz (by decide); have hNeM := hSzDisj hVAcc hkj hVInit.2.1 hMSz (by decide); have hNeP := hSzDisj hVAcc hkj hVInit.2.1 hPSz (by decide)
        have hUnch253 : (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → sPost.mem x = sPre.mem x) →
            UserSecurity.splBalance sPre (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ≤ UserSecurity.splBalance sPost (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) ∧
            (∀ x, inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x → ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64) 8 x → sPost.mem x = sPre.mem x) := fun hAll => by
          have hPD := dataPtr_toNat (a := accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) (by omega)
          have h64 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) + 64).toNat = (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 88 + 64 := by rw [u64_add_toNat_noWrap (by rw [hPD]; have : (64 : UInt64).toNat = 64 := rfl; omega), hPD]; rfl
          exact ⟨by unfold UserSecurity.splBalance UserSecurity.SPL_TOKEN_AMOUNT_OFF
                    rw [readU64_eq_of_memEqRange (s1 := sPost) (s2 := sPre) (by rw [h64]; omega) fun x hx => hAll x (by unfold inSpan at hx; unfold inSpanNat; rw [h64] at hx; have : (8 : UInt64).toNat = 8 := rfl; omega)]
                    exact Nat.le_refl _, fun x hx _ => hAll x hx⟩
        have hCore := fun x (hx : inSpanNat (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j) 253 x) =>
          have hx' : (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat ≤ x.toNat ∧ x.toNat < (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j).toNat + 253 := hx
          And.intro (by omega : ACC_MEM_LO.toNat ≤ x.toNat) (And.intro (hNotData hj hjd hnd hndD x hx'.1 (by rw [hOr, hVInit.2.1]; omega) (Or.inl hNeD) (Nat.le_of_eq hDSz.symm))
            (And.intro (hNotData hj hjm hnd hndM x hx'.1 (by rw [hOr, hVInit.2.1]; omega) (Or.inl hNeM) (m := 352) (by rw [hMSz]; decide))
              (And.intro (hNotData hj hjp hnd hndP x hx'.1 (by rw [hOr, hVInit.2.1]; omega) (Or.inl hNeP) (Nat.le_of_eq hPSz.symm))
                (fun lp hlp => by obtain ⟨jlp, hjlp, hndLP, hEq, hLPSz, _⟩ := hLPIdx lp hlp; rw [hEq]; exact hNotData hj hjlp hnd hndLP x hx'.1 (by rw [hOr, hVInit.2.1]; omega) (Or.inl (hSzDisj hVAcc hkj hVInit.2.1 hLPSz (by decide))) (Nat.le_of_eq hLPSz.symm) : ∀ lp, mLiqPfl = some lp → ¬ inSpanNat (AccountView.dataPtr lp) PflOff.size.toNat x))))
        rcases hNoCpiOrCpi with hNo | ⟨_, _, _, _, hTcb, hCpiFr, hLTCredit⟩
        · exact hUnch253 fun x hx => have ⟨h1, h2, h3, h4, h5⟩ := hCore x hx; hNo x h1 h2 h3 h4 h5
        · have hVpNeV : (metas[jv]'hjv).key ≠ df.vaultTokKey := fun hEq =>
            foreign_vault_not_pda_src df tcb c metas signers ix hVaultNotSig hB hInv0.1 hjd hjv hndD hndV hDexEq
              (fun hC hO hD hS => hTcb df.percProgId df.dexKey df.vaultPdaKey vaultBump tcb hC (hPtrNe hjv hjd hndV hndD (hSzDisj hVAcc hEq hVInit.2.1 hDSz (by decide)))
                (hPtrNe hjv hjm hndV hndM (hSzDisj hVAcc hEq hVInit.2.1 hMSz (by decide))) (hPtrNe hjv hjp hndV hndP (hSzDisj hVAcc hEq hVInit.2.1 hPSz (by decide))) hO hD hS) hEq
          have hNeV : j ≠ jv := fun h => by subst h; exact hVpNeV hkj
          by_cases hEqLT : j = jlt
          · subst hEqLT
            have hNat0 := serializeTx_slot_readU32 c metas signers ix df.percProgId hB hj hnd 109 (by rw [hOr, hVInit.2.1]; decide); rw [hOr, show UInt64.ofNat 109 = (109 : UInt64) from rfl] at hNat0
            exact hLTCredit (hNat0.trans hVNat) (hPtrNe hj hjd hnd hndD hNeD) (hPtrNe hj hjm hnd hndM hNeM) (hPtrNe hj hjp hnd hndP hNeP) fun lp hlp hEq => by
              have ⟨_, _, hLPLen, _⟩ := hLPInfo lp hlp; rw [← hEq] at hLPLen; rw [(mkInfo hj hnd).2.2.2.2.2.2.1, hOr, hVInit.2.1] at hLPLen; exact absurd hLPLen (by decide)
          · exact hUnch253 fun x hx => by
              have ⟨h1, h2, h3, h4, h5⟩ := hCore x hx; unfold inSpanNat at hx
              exact hCpiFr x h1 h2 h3 h4 h5 (mkDisj hj hjv hNeV hnd hndV x hx.1 (by rw [hOr, hVInit.2.1]; omega)).2.2.1 (mkDisj hj hjlt hEqLT hnd hndLT x hx.1 (by rw [hOr, hVInit.2.1]; omega)).2.2.1
    have ⟨hUsrPost, hCapLe⟩ := chainIdleUser_of_unchanged (c' := commitTx c metas signers sPost) hInv0.2.1 fun pA2 hP2 => by
      rw [hPAcc] at hP2; cases hP2; exact hPercUnch pKey pA hPAcc hPOwn fun j hj hkj => ⟨hSzDisj hPAcc hkj hPSz0 hDSz (by decide), hSzDisj hPAcc hkj hPSz0 hMSz (by decide), fun h => by subst h; exact hPflNeP hkj,
        fun lp _ jlp hjlp hndLP hEq _ hLPD h => by subst h; rw [hEq] at hLPD; exact hDexEq (hId.2.2.2.1.symm.trans (hLPD.symm.trans ((hSlotPk hjlp hndLP (hAcctEq hPAcc hkj) PflOff.dex (by rw [hPSz0]; decide)).trans hPDex)))⟩
    have ⟨hMktPost, hNav⟩ := chainMktIns_of_unchanged (c' := commitTx c metas signers sPost) hInv0.2.2.1 fun mA2 hM2 => by
      rw [hMAcc] at hM2; cases hM2; exact hPercUnch mKey mA hMAcc hMOwn fun j hj hkj => ⟨hSzDisj hMAcc hkj hMSz0 hDSz (by decide), fun h => by subst h; exact hMktNeM hkj,
        hSzDisj hMAcc hkj hMSz0 hPSz (by decide), fun _ _ _ _ _ _ hLPSz _ => hSzDisj hMAcc hkj hMSz0 hLPSz (by decide)⟩
    exact ⟨⟨hDexPost, hUsrPost, hMktPost, hRecPost, hRewOut⟩, hCapLe, hNav, hRecShEq⟩

end Percolator.Verify.ChainTargetOp12
