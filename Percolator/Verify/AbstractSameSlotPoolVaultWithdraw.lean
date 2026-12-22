import Percolator.Verify.TypedSameSlotPoolVaultWdCpi
import Percolator.Verify.AbstractSameSlotPoolVaultDeposit
import Percolator.Verify.AbstractSameSlotPoolVaultNonLiq

/-!
Same-slot timing and withdrawal-rights accounting for `PercolatorVault`
Op 3 (`WithdrawVault`) and the unified `vault_dispatch_step`.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultWithdraw

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace TypedShareLedgerOps TypedShareLedgerVault TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultWithdraw TypedShareLedgerVaultWithdrawCommit TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit TypedShareLedgerVaultTrace
open Percolator.Verify.TypedSameSlotPoolTypes TypedSameSlotPoolTrace TypedSameSlotPoolVaultPres
open Percolator.Verify.AbstractSameSlotPoolVaultNonLiq AbstractSameSlotPoolVaultDeposit
open Percolator.Verify.TypedSameSlotPoolVaultWdSteps TypedSameSlotPoolVaultWdBook
open Percolator.Verify.TypedSameSlotPoolVaultWdRights TypedSameSlotPoolVaultWdCpi

private theorem wd_cpi_same_slot {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {u t : SvmState} {b : TxSlotBundle c metas signers ix p.program 11}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (inv : PoolLedger p c) (st : WdStaged p c metas signers ix hCpi a payout mk nm u t b) :
    timing p (commitTx c metas signers t) = timing p (commitTx c metas signers u) ∧
      ∀ r, rights p (commitTx c metas signers t) r ≤ rights p (commitTx c metas signers u) r := by
  by_cases hp0 : payout = 0
  · have ht : t = u := vault_withdraw_zero_cpi_state (hp0 ▸ st.cpiRun)
    rw [ht]
    exact ⟨rfl, fun _ => Nat.le_refl _⟩
  · have positive : payout > 0 := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun h => hp0 (UInt64.toNat_inj.mp h))
    let L := txSlotLayout c metas signers ix p.program hCpi bounds
    let idx (j : Fin 11) : OriginalSlotIndex (txAccSpecs c metas signers) :=
      ⟨⟨j.val, (txAccSpecs_length c metas signers) ▸ Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (st.nd j)⟩
    have entryLengths := wd_entry_lengths (hCpi := hCpi) st.nd st.frame
    have capacity : L.Capacity u := fun i => entryLengths i ▸ Nat.le_add_right _ _
    obtain ⟨trailing, trails, trailLength, trailPath, trailSlots⟩ :=
      withdraw_trail_checked b st.nd st.bindings st.frame st.fitCount st.trailEq st.room st.hi positive st.cpiRun
    obtain ⟨accs, bump, staged, prep, stack, pointers, transfer, handlerStage, linkedStage⟩ :=
      withdraw_pos_payout_execution positive (Nat.le_trans (by decide) st.room) st.hi st.cpiRun
    have low := stack.1
    have high := stack.2
    have hb := st.bindings
    simp only [List.cons.injEq, and_true] at hb
    obtain ⟨_, _, _, dest, dex, pfl, auth, mint, dv, tok, _⟩ := hb
    have slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), ∃ i, staged.readU64 (accs + k) = L.slotPtr i :=
      fun k member => by
        have hit : staged.readU64 (accs + k) ∈
            ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun off => staged.readU64 (accs + off)) :=
          List.mem_map.mpr ⟨k, member, rfl⟩
        rw [pointers] at hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with eq | eq | eq | eq | eq | eq | eq
        all_goals first | exact ⟨idx 4, eq.trans dex⟩ | exact ⟨idx 5, eq.trans pfl⟩ |
          exact ⟨idx 6, eq.trans auth⟩ | exact ⟨idx 3, eq.trans dest⟩ | exact ⟨idx 7, eq.trans mint⟩ |
          exact ⟨idx 8, eq.trans dv⟩ | exact ⟨idx 9, eq.trans tok⟩
    have lengths (i : OriginalSlotIndex (txAccSpecs c metas signers)) :
        (staged.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := by
      have size := congrArg ByteArray.size (takeover_stack_readback i Pubkey.zero false capacity prep).2
      simp only [readChainAcctFromSlot_size] at size
      have addr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset :=
        u64_add_assoc (L.slotPtr i) ABI.accLamportsOffset 8
      exact (addr ▸ size).trans (addr ▸ entryLengths i)
    have hRm := st.room
    have hHi := st.hi
    obtain ⟨buf, called, wire, ok, scratch, opcode, _⟩ := withdraw_cpi_decode_trail
      (by omega) (by omega) slots trailing trailLength (takeover_trail_path_stack prep trailPath)
      trailSlots lengths transfer
    let call : CpiCallArgs := ⟨buf, buf + 280, 7 + nm, buf + 1136 + 56, 1⟩
    have cfg := wd_transfer_config a.percProg mk accs payout a.vault.keyPtr nm bump staged () t transfer
    have callCfg := takeover_call_config ok.run
    have noLinked : called.linkedCalleeProgs = [] :=
      (callCfg.2.1.symm.trans cfg.2).trans (linkedStage.trans st.unlinked)
    have direct : cpiModeOf called (call.inv called) = .direct := by
      simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
    have callEnv : CpiAgaveTxStrict p.program L called.cpiHandler :=
      (scratch.handler.trans (handlerStage.trans st.handler)) ▸ env
    have step : OriginalSlotCall L call called t := originalSlot_call_of_wire wire (fun v member => by
      rcases List.mem_append.mp member with base | extra
      · obtain ⟨k, hk0, rfl⟩ := List.mem_map.mp base
        exact slots k hk0
      · exact trailSlots v extra) ok direct callEnv.2
    have scratchFrame : MemStackOr staged called (fun _ => False) := fun x outside =>
      scratch.agreeAccMem (by omega) x (Nat.le_of_not_gt (fun low0 => outside (Or.inl low0)))
    have reject : defaultCpiHandler called.mem (call.inv called) = (1, called.mem) := by
      have table := pointers
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at table
      have infoLength : (expectedCpiInfo staged (call.infosPtr + 56) a.vaultPfl).dataLen ≠ 165 := fun equal => by
        have hdr := (withdraw_pre_cpi_facts b st.nd st.frame).1 5
        have same := (lengths (idx 5)).trans (entryLengths (idx 5)).symm
        dsimp only [OriginalSlotLayout.lamportsPtr] at same
        rw [u64_add_assoc] at same
        change (staged.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat =
          (u.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat at same
        have nat : (staged.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat = 165 :=
          pfl ▸ congrArg UInt64.toNat equal
        exact st.pflSize (hdr.2.symm.trans (same.symm.trans nat))
      have hKeySlot (i : Fin 11) (hne1 : i ≠ 1) (hne2 : i ≠ 2) : accKey called (b.slotPtr i.val) = b.key i := by
        have hiInfo := b.slot_info (st.nd i)
        have h8 : ABI.accKeyOffset.toNat = 8 := rfl
        have kOff : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 := by
          rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8]
        refine (readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (b.slotPtr i.val))
          (s1 := called) (s2 := b.sPre) (by omega) fun x hx => ?_).trans hiInfo.2.2.2.1
        apply (st.frame.trans (prep.trans_same scratchFrame)) x
        have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have h32 : (32 : UInt64).toNat = 32 := rfl
        have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
        have h8' : (8 : UInt64).toNat = 8 := rfl
        unfold withdrawFootprint at *
        have hLamDisj (k : Fin 11) (hnek : k ≠ i)
            (hLam : inSpan (b.slotPtr k.val + ABI.accLamportsOffset) 8 x) : False := by
          have disj := TxCommitFrame.slotDisjoint hnek (st.nd k) (st.nd i)
          have hkInfo := b.slot_info (st.nd k)
          have lOff := u64_add_toNat_noWrap (a := b.slotPtr k.val) (b := ABI.accLamportsOffset) (by omega)
          unfold TxCommitFrame.SlotDisjoint at disj
          unfold inSpan at hx hLam
          rw [kOff] at hx
          change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disj
          omega
        rintro (hLo | hFoot | ⟨⟩ | ⟨⟩)
        · unfold inSpan at hx
          omega
        · rcases hFoot with ⟨j, _, nj, hData⟩ | hLam1 | hLam2
          · have hjInfo := b.slot_info nj
            have dp := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
            change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x at hData
            unfold inSpanNat at hData
            rw [TxSlotBundle.dataPtr, dp] at hData
            unfold inSpan at hx
            rw [kOff] at hx
            by_cases eqj : j = i
            · subst j
              omega
            · have disj := TxCommitFrame.slotDisjoint eqj nj (st.nd i)
              unfold TxCommitFrame.SlotDisjoint at disj
              change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disj
              omega
          · exact hLamDisj 1 hne1.symm hLam1
          · exact hLamDisj 2 hne2.symm hLam2
      have hNe45 : memEq32 called.mem (AccountView.keyPtr a.dex) (AccountView.keyPtr a.vaultPfl) = false := by
        rw [Bool.eq_false_iff]
        intro hEq
        have hpk := (memEq32_iff_readPubkey called _ _).mp hEq
        change accKey called a.dex = accKey called a.vaultPfl at hpk
        rw [dex, pfl] at hpk
        change accKey called (b.slotPtr (4 : Fin 11).val) = accKey called (b.slotPtr (5 : Fin 11).val) at hpk
        rw [hKeySlot 4 (by decide) (by decide), hKeySlot 5 (by decide) (by decide)] at hpk
        exact b.key_ne (by decide : (4 : Fin 11) ≠ 5) (st.nd 4) (st.nd 5) hpk
      apply wd_default_rejects_pfl wire.dataLen opcode _ infoLength
      intro dex' pfl' rest' hRes
      unfold resolveDefaultCpiInfos at hRes
      split at hRes
      · cases hRes
      · have hInfos := wire.infos
        have hMetas := wire.metas
        change (call.inv called).infos = expectedCpiInfosList staged (buf + 280)
          ([staged.readU64 (accs + 0), staged.readU64 (accs + 8), staged.readU64 (accs + 16),
            staged.readU64 (accs + 24), staged.readU64 (accs + 32), staged.readU64 (accs + 40),
            staged.readU64 (accs + 48)] ++ trails) at hInfos
        change decodeCpiMetas called.mem (call.inv called).metasPtr (call.inv called).metasLen.toNat =
          expectedCpiMetasList ([(staged.readU64 (accs + 0), 1, 0), (staged.readU64 (accs + 8), 1, 0),
            (staged.readU64 (accs + 16), 0, 1), (staged.readU64 (accs + 24), 1, 0),
            (staged.readU64 (accs + 32), 0, 0), (staged.readU64 (accs + 40), 1, 0),
            (staged.readU64 (accs + 48), 0, 0)] ++ trails.map (fun a => (a, 0, 0))) at hMetas
        rw [hMetas, hInfos, table.1, table.2.1] at hRes
        dsimp only [List.cons_append] at hRes
        rw [expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, resolveCpiMetaInfos] at hRes
        rw [List.find?_cons, show (expectedCpiInfo staged (buf + 280) a.dex).keyPtr = AccountView.keyPtr a.dex from rfl,
          memEq32_self] at hRes
        dsimp only at hRes
        rw [expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, resolveCpiMetaInfos] at hRes
        rw [List.find?_cons, show (expectedCpiInfo staged (buf + 280) a.dex).keyPtr = AccountView.keyPtr a.dex from rfl,
          hNe45] at hRes
        rw [List.find?_cons, show (expectedCpiInfo staged (buf + 280 + 56) a.vaultPfl).keyPtr =
          AccountView.keyPtr a.vaultPfl from rfl, memEq32_self] at hRes
        dsimp only at hRes
        generalize resolveCpiMetaInfos _ _ _ = resTl at hRes
        cases resTl with
        | none => cases hRes
        | some tl => exact (List.cons.inj (List.cons.inj (Option.some.inj hRes)).2).1.symm
    have hPrepAll : MemStackOr u called (fun _ => False) := prep.trans_same scratchFrame
    have capCalled : L.Capacity called := originalSlot_capacity_of_stack_frame hPrepAll capacity
    refine wd_mid_to_post (hCpi := hCpi) hk bounds (wd_mid_pool hk inv st) ?_ ?_
    · intro i key exec ho
      have hU := takeover_stack_readback i key exec capacity hPrepAll
      have hT := takeover_one_cpi_owned_readback i key exec callEnv.1 step capCalled (hU.1.trans ho)
      exact ⟨hT.1.trans hU.1, hT.2.trans hU.2⟩
    · intro i key exec hno hyes
      exact takeover_one_cpi_assigned_zero i key exec callEnv.1 step capCalled reject
        (fun h => hno ((takeover_stack_readback i key exec capacity hPrepAll).1.symm.trans h)) hyes

theorem vault_withdraw_step {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = 3) (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    let fl := vaultStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧
      (∀ r, rights p post r + (if fl.receipt = r then fl.burn else 0) ≤ rights p c r) := by
  dsimp only [executeChainTxnWithCpi, vaultStepFlow, mkStepFlow]
  cases hdisp : PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) with
  | err _ _ => exact ⟨rfl, fun _ => by simp only [ite_self, Nat.add_zero, Nat.le_refl]⟩
  | ok r t =>
      cases r
      have valid := serializeTxWithCpi_valid_input_of_bounds c metas signers ix p.program hCpi bounds
      have hread := ChainLiveness.serializeTx_ix_readU8 c metas signers ix p.program bounds 0 nonempty
      simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, opcode] at hread
      obtain ⟨a, payout, mk, nm, u, b, st⟩ := wd_bookkeeping hk bounds inv (vault_dispatch_withdraw_run
        valid.parseIxOnly_valid (by simpa only [serializeTxWithCpi_readU8] using hread) hdisp)
      have hStRts := wd_staged_rights hk st
      have hCpi := wd_cpi_same_slot hk bounds env inv st
      refine ⟨hCpi.1.trans st.tim, fun r => ?_⟩
      have hlt : 2 < metas.length := Nat.lt_of_lt_of_le (by decide) b.hLen
      have h0 : (metas[0]?).map TxAccMeta.key = some (b.key 0) :=
        congrArg (Option.map TxAccMeta.key) (List.getElem?_eq_getElem (by omega))
      have h1 : ((metas[1]?).map TxAccMeta.key).getD Pubkey.zero = b.key 1 :=
        congrArg (fun o => (o.map TxAccMeta.key).getD Pubkey.zero) (List.getElem?_eq_getElem (by omega))
      have h2 : (metas[2]?).map TxAccMeta.key = some (b.key 2) :=
        congrArg (Option.map TxAccMeta.key) (List.getElem?_eq_getElem hlt)
      have hle := hCpi.2 r
      have hst := hStRts r
      simp only [nonempty, true_and, h0, h1, h2, Option.some.injEq, opcode,
        show (3 : UInt8) ≠ 2 from by decide, ↓reduceIte]
      by_cases hm : b.key 0 = p.key ∧ b.key 2 = p.owner
      all_goals simp only [hm, and_self, true_and, ↓reduceIte, ite_self, Nat.add_zero] at hst ⊢
      all_goals omega

theorem vault_dispatch_step {p : Pool} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (hk : p.kind = .vault) (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveTxStrict p.program (txSlotLayout c metas signers ix p.program hCpi bounds) hCpi)
    (noSettle : byteArrayRead ix 0 ≠ 9)
    (prot : (timing p c).protectedPool) (inv : PoolLedger p c) :
    let post := executeChainTxnWithCpi c p.program PercolatorVault.dispatch metas signers ix hCpi
    let fl := vaultStepFlow p c metas signers ix hCpi
    timing p post = timing p c ∧
      (∀ r, rights p post r + (if fl.receipt = r then fl.burn else 0) ≤ rights p c r) := by
  by_cases hne : 0 < ix.size
  · by_cases h2 : byteArrayRead ix 0 = 2
    · have hdep := vault_deposit_step hk bounds env hne h2 prot inv
      have hburn : (vaultStepFlow p c metas signers ix hCpi).burn = 0 := by
        unfold vaultStepFlow mkStepFlow
        cases PercolatorVault.dispatch ACC_MEM_LO (serializeTxWithCpi c metas signers ix p.program hCpi) with
        | err _ _ => rfl
        | ok _ _ =>
            by_cases hcond : 0 < ix.size ∧ (metas[0]?).map TxAccMeta.key = some p.key ∧
                (metas[2]?).map TxAccMeta.key = some p.owner
            · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, h2, ↓reduceIte]
            · simp only [hcond, ↓reduceIte]
      exact ⟨hdep.1, fun r => by
        simp only [hburn, ite_self, Nat.add_zero]
        exact hdep.2 r⟩
    · by_cases h3 : byteArrayRead ix 0 = 3
      · exact vault_withdraw_step hk bounds env hne h3 inv
      · exact vault_nonliq_step hk bounds env inv (Or.inr ⟨h2, h3, noSettle⟩)
  · exact vault_nonliq_step hk bounds env inv (Or.inl (by omega))

end Percolator.Verify.AbstractSameSlotPoolVaultWithdraw

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultWithdraw."
