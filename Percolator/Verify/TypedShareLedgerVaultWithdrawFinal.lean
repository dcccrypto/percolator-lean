import Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
import Percolator.Verify.TypedShareLedgerVaultDeposit
import Percolator.Verify.TypedShareLedgerVaultWithdrawCommit

/-!
Positive-payout preservation from explicit withdrawal-stage facts, using the original-slot
CPI readback theorems. The trace relation records compiled transactions with their immutable
transaction layouts. A concrete compiled cancellation changes the pending aggregate from one
to zero while preserving the share ledger and exactly 1000 dead shares.

The unrestricted withdrawal-handler composition, all-opcode step preservation and full trace
ledger preservation are not yet proved in this module.
-/

namespace Percolator.Verify.TypedShareLedgerVaultWithdrawFinal

open LeanSVM LeanSVM.Verify Percolator
open LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.TypedShareLedgerVault
open Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open LeanSVM.Verify.TxCommitFrame

/-- Withdrawal marshaling retains the callback and the linked-program configuration. -/
private theorem withdraw_transfer_config (perc trail : AccountView) (accs amount vk count : Ptr)
    (bump : UInt8) :
    TakeoverConfig (cpiVaultTransfer7 perc accs IxOp.withdrawCollateral amount vk bump 1 trail count) := by
  unfold cpiVaultTransfer7
  iterate 8
    refine TakeoverConfig.bind (TakeoverConfig.pureM SvmPeel.PureOp.pureM) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.alloc _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store8 _ _ _) (fun _ => ?_)
  refine TakeoverConfig.bind (TakeoverConfig.store64 _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.write_meta _ _ _ _) (fun _ => ?_)
  iterate 7
    refine TakeoverConfig.bind (TakeoverConfig.info _ _) (fun _ => ?_)
  apply TakeoverConfig.ite (0 < count)
  · intro _
    refine TakeoverConfig.bind (takeover_trail_config _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM
  · intro _
    refine TakeoverConfig.bind (TakeoverConfig.instruction _ _ _ _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.seeds _ _ _) (fun _ => ?_)
    refine TakeoverConfig.bind (TakeoverConfig.syscall _ _ _ _ _) (fun _ => ?_)
    exact TakeoverConfig.pureM SvmPeel.PureOp.pureM

/-- A single original-slot call preserves the ledger already written by withdrawal bookkeeping. -/
private theorem withdraw_call_commit_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {s pre t : SvmState} {call : CpiCallArgs}
    (bounds : AgaveTxBounds c metas signers ix)
    (env : CpiAgaveStrict progId pre.cpiHandler)
    (step : OriginalSlotCall (txSlotLayout c metas signers ix progId hCpi bounds) call pre t)
    (cap : (txSlotLayout c metas signers ix progId hCpi bounds).Capacity s)
    (scratch : MemStackOr s pre (fun _ => False))
    (reject : defaultCpiHandler pre.mem (call.inv pre) = (1, pre.mem))
    (inv : VaultShareLedgerInv progId vault keys dead (commitTx c metas signers s)) :
    VaultShareLedgerInv progId vault keys dead (commitTx c metas signers t) := by
  let L := txSlotLayout c metas signers ix progId hCpi bounds
  have capPre := originalSlot_capacity_of_stack_frame scratch cap
  have ownedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (owner : readPubkey s (L.ownerPtr i) = progId) :
      TakeoverAccountEq (readChainAcctFromSlot s key (L.slotPtr i) exec)
        (readChainAcctFromSlot t key (L.slotPtr i) exec) := by
    have before := takeover_stack_readback i key exec cap scratch
    have keep := takeover_one_cpi_owned_readback i key exec env step capPre (before.1.trans owner)
    exact TakeoverAccountEq.of_data (keep.1.trans before.1) (keep.2.trans before.2)
  have assignedSlot (i : OriginalSlotIndex (txAccSpecs c metas signers)) (key : Pubkey) (exec : Bool)
      (before : readPubkey s (L.ownerPtr i) ≠ progId)
      (after : readPubkey t (L.ownerPtr i) = progId) :
      byteArrayReadU32 (readChainAcctFromSlot t key (L.slotPtr i) exec).data 0 = 0 := by
    have keep := takeover_stack_readback i key exec cap scratch
    apply takeover_one_cpi_assigned_zero i key exec env step capPre reject _ after
    intro owned
    exact before (keep.1.symm.trans owned)
  apply takeover_ledger_of_account_fields (c := commitTx c metas signers s)
  · intro key a old owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers s writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot s key (L.slotPtr i) (c.acctOrEmpty key).executable = a :=
        Option.some.inj (lookup.symm.trans old)
      have initial : readPubkey s (L.ownerPtr i) = progId := by
        change (readChainAcctFromSlot s key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
        rw [same, owner]
      have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
      rw [same] at eq
      exact ⟨_, commitTx_writable_at_slot c metas signers t writable hj keyEq nd, eq⟩
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers s readonly] at old
      exact ⟨a, (commitTx_readOnly_eq c metas signers t readonly).trans old,
        TakeoverAccountEq.of_data rfl rfl⟩
  · intro key b post owner
    by_cases writable : metaIsWritable metas key = true
    · obtain ⟨j, hj, keyEq, nd, lookup⟩ := commitTx_writable_slot c metas signers t writable
      let i : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j, by simpa only [txAccSpecs_length] using hj⟩, nd⟩
      have same : readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable = b :=
        Option.some.inj (lookup.symm.trans post)
      by_cases initial : readPubkey s (L.ownerPtr i) = progId
      · left
        have eq := ownedSlot i key (c.acctOrEmpty key).executable initial
        rw [same] at eq
        exact ⟨_, commitTx_writable_at_slot c metas signers s writable hj keyEq nd, initial, eq⟩
      · right
        have final : readPubkey t (L.ownerPtr i) = progId := by
          change (readChainAcctFromSlot t key (L.slotPtr i) (c.acctOrEmpty key).executable).owner = progId
          rw [same, owner]
        have zero := assignedSlot i key (c.acctOrEmpty key).executable initial final
        rwa [same] at zero
    · have readonly := Bool.eq_false_iff.mpr writable
      rw [commitTx_readOnly_eq c metas signers t readonly] at post
      exact Or.inl ⟨b, (commitTx_readOnly_eq c metas signers s readonly).trans post, owner,
        TakeoverAccountEq.of_data rfl rfl⟩
  · exact inv


private theorem withdraw_default_rejects_portfolio {mem : Ptr → UInt8} {inv : CpiInvocation}
    (length : inv.dataLen = 9) (opcode : mem inv.dataPtr = IxOp.withdrawCollateral)
    (pflNot165 : ∀ dex pfl rest,
      resolveDefaultCpiInfos mem inv = some (dex :: pfl :: rest) → pfl.dataLen ≠ 165) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
      opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
    cases isSystem
    · simp -zeta only [Bool.false_eq_true, ite_false]
      cases isSplTokenV1
      · rfl
      · simp -zeta [opSpl, opcode, IxOp.withdrawCollateral, length]
        cases resolved with
        | nil => rfl
        | cons dex rest =>
          cases rest with
          | nil => rfl
          | cons pfl tail =>
            cases tail with
            | nil => rfl
            | cons auth tail => simp -zeta [validTokSize, pflNot165 dex pfl _ hRes]
    · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
      repeat' split
      all_goals rfl
/-- A positive payout preserves any ledger already holding on the pre-CPI committed state. -/
theorem withdraw_payment_preserves_shared {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead : Nat} {u t : SvmState}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {trails : List AccountView}
    (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (handler : u.cpiHandler = hCpi) (unlinked : u.linkedCalleeProgs = [])
    (room : 1265 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (trailing : nm.toNat ≤ 8) (trailLength : trails.length = nm.toNat)
    (trailPath : TakeoverTrailPath u mk trails)
    (trailSlots : ∀ a ∈ trails,
      ∃ i, a = (txSlotLayout c metas signers ix progId hCpi b.hB).slotPtr i)
    (entryLengths : ∀ i,
      (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
        (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i)
    (pflSize : (b.acct 5).data.size ≠ 165)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi b.hB) hCpi)
    (ledger : VaultShareLedgerInv progId vault keys dead (commitTx c metas signers u))
    (frame : MemStackOr b.sPre u (withdrawFootprint b))
    (positive : payout > 0)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  let L := txSlotLayout c metas signers ix progId hCpi b.hB
  let idx (j : Fin 11) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  have slot (j : Fin 11) : b.slotPtr j.val = L.slotPtr (idx j) := rfl
  have capacity : L.Capacity u := by
    intro i
    rw [entryLengths i]
    exact Nat.le_add_right _ _
  obtain ⟨accs, bump, staged, prep, stack, pointers, transfer, handlerStage, linkedStage⟩ :=
    withdraw_pos_payout_execution positive (by omega) hi run
  have low := stack.1
  have high := stack.2
  have slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      ∃ i, staged.readU64 (accs + k) = L.slotPtr i := by
    intro k member
    have hit : staged.readU64 (accs + k) ∈
        ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
          (fun off => staged.readU64 (accs + off)) := List.mem_map.mpr ⟨k, member, rfl⟩
    rw [pointers] at hit
    simp only [List.cons.injEq, and_true] at bindings
    obtain ⟨_, _, _, dest, dex, pfl, auth, mint, dv, tok, _⟩ := bindings
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with eq | eq | eq | eq | eq | eq | eq
    · exact ⟨idx 4, eq.trans dex⟩
    · exact ⟨idx 5, eq.trans pfl⟩
    · exact ⟨idx 6, eq.trans auth⟩
    · exact ⟨idx 3, eq.trans dest⟩
    · exact ⟨idx 7, eq.trans mint⟩
    · exact ⟨idx 8, eq.trans dv⟩
    · exact ⟨idx 9, eq.trans tok⟩
  have capStage := originalSlot_capacity_of_stack_frame prep capacity
  have lengths (i : OriginalSlotIndex (txAccSpecs c metas signers)) :
      (staged.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := by
    have before := takeover_stack_readback i Pubkey.zero false capacity prep
    have size := congrArg ByteArray.size before.2
    simp only [readChainAcctFromSlot_size] at size
    change (staged.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat = _ at size
    have addr : L.lamportsPtr i + 8 = L.slotPtr i + ABI.accDataLenOffset := by
      change L.slotPtr i + ABI.accLamportsOffset + 8 = _
      rw [u64_add_assoc]
      rfl
    rw [addr, size]
    have entry : (u.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := entryLengths i
    rw [addr] at entry
    exact entry
  obtain ⟨buf, called, wire, ok, scratch, opcode, _⟩ := withdraw_cpi_decode_trail
    (by omega) (by omega) slots trailing trailLength (takeover_trail_path_stack prep trailPath)
    trailSlots lengths transfer
  let call : CpiCallArgs := ⟨buf, buf + 280, 7 + nm, buf + 1136 + 56, 1⟩
  have cfg := withdraw_transfer_config a.percProg mk accs payout a.vault.keyPtr nm bump
    staged () t transfer
  have callCfg := takeover_call_config ok.run
  have noLinked : called.linkedCalleeProgs = [] := by
    rw [← callCfg.2.1, cfg.2]
    exact linkedStage.trans unlinked
  have direct : cpiModeOf called (call.inv called) = .direct := by
    simp only [cpiModeOf, noLinked, List.contains_nil, Bool.false_eq_true, ite_false]
  have stageHandler : staged.cpiHandler = hCpi := handlerStage.trans handler
  have callEnv : CpiAgaveTxStrict progId L called.cpiHandler := by
    rw [scratch.handler, stageHandler]
    exact env
  have step : OriginalSlotCall L call called t := by
    apply originalSlot_call_of_wire wire _ ok direct callEnv.2
    intro a member
    rcases List.mem_append.mp member with base | extra
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp base
      exact slots k hk
    · exact trailSlots a extra
  have scratchFrame : MemStackOr staged called (fun _ => False) := by
    intro x outside
    apply scratch.agreeAccMem (by omega)
    exact Nat.le_of_not_gt (fun low => outside (Or.inl low))
  have reject : defaultCpiHandler called.mem (call.inv called) = (1, called.mem) := by
    have table := pointers
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at table
    have dexEqS := table.1
    have pfl := table.2.1
    have dexBinding : a.dex = b.slotPtr 4 := by
      simp only [List.cons.injEq, and_true] at bindings
      exact bindings.2.2.2.2.1
    have pflBinding : a.vaultPfl = b.slotPtr 5 := by
      simp only [List.cons.injEq, and_true] at bindings
      exact bindings.2.2.2.2.2.1
    have infoLength : (expectedCpiInfo staged (buf + 280 + 56) a.vaultPfl).dataLen ≠ 165 := by
      intro equal
      have nat := congrArg UInt64.toNat equal
      have hdr := (withdraw_pre_cpi_facts b nd frame).1 5
      have before := takeover_stack_readback (idx 5) Pubkey.zero false capacity prep
      have same := congrArg ByteArray.size before.2
      simp only [readChainAcctFromSlot_size] at same
      change (staged.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat =
        (u.readU64 (b.slotPtr 5 + ABI.accDataLenOffset)).toNat at same
      apply pflSize
      change (staged.readU64 (a.vaultPfl + ABI.accDataLenOffset)).toNat = 165 at nat
      rw [pflBinding, same] at nat
      exact hdr.2.symm.trans nat
    have hKeySlot (i : Fin 11) (hne1 : i ≠ 1) (hne2 : i ≠ 2) :
        accKey called (b.slotPtr i.val) = b.key i := by
      have hiInfo := b.slot_info (nd i)
      have h8 : ABI.accKeyOffset.toNat = 8 := rfl
      have kOff : (AccountView.keyPtr (b.slotPtr i.val)).toNat = (b.slotPtr i.val).toNat + 8 := by
        rw [AccountView.keyPtr, u64_add_toNat_noWrap (by
          rw [h8]
          omega), h8]
      have allFrame := frame.trans (prep.trans_same scratchFrame)
      have rd := readPubkey_eq_of_memEqRange (a := AccountView.keyPtr (b.slotPtr i.val))
        (s1 := called) (s2 := b.sPre) (by omega) fun x hx => by
          apply allFrame x
          intro bad
          rcases bad with hLo | (hFoot | hFalse)
          · have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
            unfold inSpan at hx
            omega
          · have h32 : (32 : UInt64).toNat = 32 := rfl
            have h88 : (88 : UInt64).toNat = 88 := rfl
            have hIn88 : inSpan (b.slotPtr i.val) 88 x := by
              unfold inSpan at hx ⊢
              omega
            unfold withdrawFootprint at hFoot
            rcases hFoot with hDirty | hLam1 | hLam2
            · rcases hDirty with ⟨j, _, nj, hData⟩
              have hjInfo := b.slot_info nj
              have dp : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
                dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
              change inSpanNat (b.dataPtr j.val) ((b.acct j).data.size + 10240) x at hData
              unfold inSpanNat at hData
              rw [dp] at hData
              unfold inSpan at hIn88
              change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hIn88
              by_cases eqj : j = i
              · subst j
                omega
              · have disj := slotDisjoint eqj nj (nd i)
                unfold SlotDisjoint at disj
                change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disj
                omega
            · have disj := slotDisjoint hne1.symm (nd 1) (nd i)
              unfold SlotDisjoint at disj
              have h1Info := b.slot_info (nd 1)
              have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
              have h8' : (8 : UInt64).toNat = 8 := rfl
              change inSpan (b.slotPtr (1 : Fin 11).val + ABI.accLamportsOffset) 8 x at hLam1
              have lOff : (b.slotPtr (1 : Fin 11).val + ABI.accLamportsOffset).toNat =
                  (b.slotPtr (1 : Fin 11).val).toNat + 72 := by
                rw [u64_add_toNat_noWrap (by
                  rw [h72]
                  omega), h72]
              unfold inSpan at hLam1 hIn88
              change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hIn88
              change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disj
              omega
            · have disj := slotDisjoint hne2.symm (nd 2) (nd i)
              unfold SlotDisjoint at disj
              have h2Info := b.slot_info (nd 2)
              have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
              have h8' : (8 : UInt64).toNat = 8 := rfl
              change inSpan (b.slotPtr (2 : Fin 11).val + ABI.accLamportsOffset) 8 x at hLam2
              have lOff : (b.slotPtr (2 : Fin 11).val + ABI.accLamportsOffset).toNat =
                  (b.slotPtr (2 : Fin 11).val).toNat + 72 := by
                rw [u64_add_toNat_noWrap (by
                  rw [h72]
                  omega), h72]
              unfold inSpan at hLam2 hIn88
              change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hIn88
              change _ + 88 + _ + 10240 ≤ _ ∨ _ + 88 + _ + 10240 ≤ _ at disj
              omega
          · cases hFalse
      exact rd.trans hiInfo.2.2.2.1
    have hNe45 : memEq32 called.mem (AccountView.keyPtr a.dex) (AccountView.keyPtr a.vaultPfl) = false := by
      rw [Bool.eq_false_iff]
      intro hEq
      have hpk := (memEq32_iff_readPubkey called _ _).mp hEq
      change accKey called a.dex = accKey called a.vaultPfl at hpk
      rw [dexBinding, pflBinding] at hpk
      change accKey called (b.slotPtr (4 : Fin 11).val) = accKey called (b.slotPtr (5 : Fin 11).val) at hpk
      rw [hKeySlot 4 (by decide) (by decide), hKeySlot 5 (by decide) (by decide)] at hpk
      exact b.key_ne (by decide : (4 : Fin 11) ≠ 5) (nd 4) (nd 5) hpk
    apply withdraw_default_rejects_portfolio wire.dataLen opcode
    intro dex' pfl' rest' hRes
    unfold resolveDefaultCpiInfos at hRes
    split at hRes
    · cases hRes
    · have hInfos := wire.infos
      change (call.inv called).infos = expectedCpiInfosList staged (buf + 280)
        ([staged.readU64 (accs + 0), staged.readU64 (accs + 8), staged.readU64 (accs + 16),
          staged.readU64 (accs + 24), staged.readU64 (accs + 32), staged.readU64 (accs + 40),
          staged.readU64 (accs + 48)] ++ trails) at hInfos
      have hMetas := wire.metas
      change decodeCpiMetas called.mem (call.inv called).metasPtr (call.inv called).metasLen.toNat =
        expectedCpiMetasList
          ([(staged.readU64 (accs + 0), 1, 0), (staged.readU64 (accs + 8), 1, 0),
            (staged.readU64 (accs + 16), 0, 1), (staged.readU64 (accs + 24), 1, 0),
            (staged.readU64 (accs + 32), 0, 0), (staged.readU64 (accs + 40), 1, 0),
            (staged.readU64 (accs + 48), 0, 0)] ++ trails.map (fun a => (a, 0, 0))) at hMetas
      rw [hMetas, hInfos, dexEqS, pfl] at hRes
      dsimp only [List.cons_append] at hRes
      rw [expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, resolveCpiMetaInfos] at hRes
      rw [List.find?_cons, show (expectedCpiInfo staged (buf + 280) a.dex).keyPtr =
          AccountView.keyPtr a.dex from rfl, memEq32_self] at hRes
      dsimp only at hRes
      rw [expectedCpiMetasList, expectedCpiMeta, expectedCpiInfosList, resolveCpiMetaInfos] at hRes
      rw [List.find?_cons, show (expectedCpiInfo staged (buf + 280) a.dex).keyPtr =
          AccountView.keyPtr a.dex from rfl, hNe45] at hRes
      rw [List.find?_cons, show (expectedCpiInfo staged (buf + 280 + 56) a.vaultPfl).keyPtr =
          AccountView.keyPtr a.vaultPfl from rfl, memEq32_self] at hRes
      dsimp only at hRes
      generalize resolveCpiMetaInfos _ _ _ = resTl at hRes
      cases resTl with
      | none => cases hRes
      | some tl =>
        have hm := (List.cons.inj (List.cons.inj (Option.some.inj hRes)).2).1
        rw [← hm]
        exact infoLength
  exact ⟨keys, withdraw_call_commit_preserves b.hB callEnv.1 step capacity
    (prep.trans_same scratchFrame) reject ledger⟩

/-- A positive payout preserves the ledger written before its single checked invocation. -/
theorem withdraw_pos_payout_preserves {progId vault : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {keys : List Pubkey} {dead burn : Nat} {u t : SvmState}
    {a : Percolator.Verify.TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64}
    {trails : List AccountView}
    (b : TxSlotBundle c metas signers ix progId 11)
    (nd : ∀ i, b.nonDup i = true)
    (bindings : [a.vault, a.receipt, a.owner, a.destTok, a.dex, a.vaultPfl, a.vaultAuthPda,
      a.mint, a.dexVault, a.tokProg, a.percProg] =
      [b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        b.slotPtr 7, b.slotPtr 8, b.slotPtr 9, b.slotPtr 10])
    (handler : u.cpiHandler = hCpi) (unlinked : u.linkedCalleeProgs = [])
    (room : 1265 ≤ u.stackSp.toNat) (hi : u.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (trailing : nm.toNat ≤ 8) (trailLength : trails.length = nm.toNat)
    (trailPath : TakeoverTrailPath u mk trails)
    (trailSlots : ∀ a ∈ trails,
      ∃ i, a = (txSlotLayout c metas signers ix progId hCpi b.hB).slotPtr i)
    (entryLengths : ∀ i,
      (u.readU64 ((txSlotLayout c metas signers ix progId hCpi b.hB).lamportsPtr i + 8)).toNat =
        (txSlotLayout c metas signers ix progId hCpi b.hB).origLen i)
    (pflSize : (b.acct 5).data.size ≠ 165)
    (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi b.hB) hCpi)
    (inv : VaultShareLedgerInv progId vault keys dead c)
    (fields : WithdrawLedgerFields b burn u)
    (frame : MemStackOr b.sPre u (withdrawFootprint b))
    (positive : payout > 0)
    (run : Percolator.Verify.TypedVaultWithdrawExists.hwCpi a payout mk nm u = .ok () t) :
    ∃ keys', VaultShareLedgerInv progId vault keys' dead (commitTx c metas signers t) := by
  obtain ⟨keys', ledger⟩ := withdraw_bookkeeping_preserves b nd inv fields frame
  exact withdraw_payment_preserves_shared b nd bindings handler unlinked room hi trailing
    trailLength trailPath trailSlots entryLengths pflSize env ledger frame positive run

/-- Compiled vault steps carry the immutable transaction layout used by every accepted CPI.
    `noSettle` keeps Op 9 (`SettleMaturedWithdrawVault`, Issue #194) outside this relation: its chain-level
    share-ledger refinement is not proved here (its handler-level accounting is in `AbstractVaultDustSettle*`). -/
inductive VaultCompiledStepNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | execute (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
      (ix : ByteArray) (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas signers ix)
      (env : CpiAgaveTxStrict progId (txSlotLayout c metas signers ix progId hCpi bounds) hCpi)
      (noSettle : byteArrayRead ix 0 ≠ 9) :
      VaultCompiledStepNoSelf progId c
        (executeChainTxnWithCpi c progId PercolatorVault.dispatch metas signers ix hCpi)
  | external {c c' : Chain} (ext : Pubkey) (different : ext ≠ progId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep ext isOffCurve isProgPda allowedSigners c c') :
      VaultCompiledStepNoSelf progId c c'
  | frame {c c' : Chain} (accounts : c'.accts = c.accts) : VaultCompiledStepNoSelf progId c c'

/-- Arbitrarily many compiled vault transactions, external transactions and slot ticks. -/
inductive VaultCompiledTraceNoSelf (progId : Pubkey) : Chain → Chain → Prop where
  | refl (c : Chain) : VaultCompiledTraceNoSelf progId c c
  | snoc {c0 c1 c2 : Chain} : VaultCompiledTraceNoSelf progId c0 c1 →
      VaultCompiledStepNoSelf progId c1 c2 → VaultCompiledTraceNoSelf progId c0 c2

private def witnessWord (v : UInt64) : ByteArray :=
  ByteArray.mk #[u64Byte v 0, u64Byte v 1, u64Byte v 2, u64Byte v 3,
    u64Byte v 4, u64Byte v 5, u64Byte v 6, u64Byte v 7]

private def witnessZeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

private def witnessKey (n : UInt64) : Pubkey := ⟨n, 0, 0, 0⟩

private def witnessPubkey (k : Pubkey) : ByteArray :=
  witnessWord k.w0 ++ witnessWord k.w1 ++ witnessWord k.w2 ++ witnessWord k.w3

private def witnessVaultData : ByteArray :=
  witnessWord MAGIC_PVAULT.toUInt64 ++ witnessZeros 144 ++ witnessWord 1001 ++
    witnessZeros 136 ++ witnessWord 1

private def witnessReceiptData : ByteArray :=
  witnessWord MAGIC_PVREC.toUInt64 ++ witnessPubkey (witnessKey 401) ++
    witnessPubkey (witnessKey 403) ++ witnessWord 1 ++ witnessWord 0 ++ witnessWord 1 ++
    witnessZeros 56

private def witnessAccount (key : Pubkey) (data : ByteArray) : ChainAcct :=
  ⟨key, witnessKey 404, 10000000, data, false⟩

private def witnessAccounts : List ChainAcct :=
  [witnessAccount (witnessKey 401) witnessVaultData,
    witnessAccount (witnessKey 402) witnessReceiptData,
    witnessAccount (witnessKey 403) .empty]

private def witnessBefore : Chain where
  accts := fun k => witnessAccounts.find? (fun a => a.key == k)
  slot := 1
  keysConsistent := by
    intro k a found
    simpa only [beq_iff_eq] using List.find?_some found

private def witnessMetas : List TxAccMeta :=
  [⟨witnessKey 401, true⟩, ⟨witnessKey 402, true⟩, ⟨witnessKey 403, false⟩]

private def witnessIx : ByteArray := ByteArray.mk #[6]

private theorem witnessBounds : AgaveTxBounds witnessBefore witnessMetas [witnessKey 403] witnessIx := by
  unfold AgaveTxBounds
  decide +kernel

private theorem witnessEnvironment :
    CpiAgaveTxStrict (witnessKey 404)
      (txSlotLayout witnessBefore witnessMetas [witnessKey 403] witnessIx
        (witnessKey 404) defaultCpiHandler witnessBounds) defaultCpiHandler :=
  ⟨defaultCpiHandler_cpiAgaveStrict (by decide +kernel) (by decide +kernel),
    defaultCpiHandler_txReallocBounded _⟩

private theorem witnessPoolLookup : witnessBefore.accts (witnessKey 401) =
    some (witnessAccount (witnessKey 401) witnessVaultData) := by
  change witnessAccounts.find? (fun a => a.key == witnessKey 401) = _
  unfold witnessAccounts
  apply List.find?_cons_of_pos
  decide +kernel

private theorem witnessReceiptLookup : witnessBefore.accts (witnessKey 402) =
    some (witnessAccount (witnessKey 402) witnessReceiptData) := by
  change witnessAccounts.find? (fun a => a.key == witnessKey 402) = _
  unfold witnessAccounts
  rw [List.find?_cons_of_neg (by decide +kernel)]
  apply List.find?_cons_of_pos
  decide +kernel

private theorem witnessInitialLedger :
    VaultShareLedgerInv (witnessKey 404) (witnessKey 401) [witnessKey 402] 1000 witnessBefore := by
  have live : VaultRecBound (witnessKey 404) (witnessKey 401) witnessBefore (witnessKey 402) := by
    refine ⟨witnessAccount (witnessKey 402) witnessReceiptData, ?_, ?_, ?_, ?_, ?_⟩
    · exact witnessReceiptLookup
    all_goals decide +kernel
  refine ⟨⟨by simp, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k member
    obtain rfl := List.mem_singleton.mp member
    exact live
  · intro k receipt
    obtain ⟨a, lookup, owner, size, magic, binding⟩ := receipt
    have member := List.mem_of_find?_eq_some lookup
    simp only [witnessAccounts, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with pool | rec | payer
    · subst a
      have wrong : (witnessAccount (witnessKey 401) witnessVaultData).data.size ≠
          vaultReceiptLayout.size := by decide +kernel
      exact False.elim (wrong size)
    · subst a
      have key := witnessBefore.keysConsistent k _ lookup
      exact List.mem_singleton.mpr key.symm
    · subst a
      have wrong : (witnessAccount (witnessKey 403) .empty).data.size ≠
          vaultReceiptLayout.size := by decide +kernel
      exact False.elim (wrong size)
  · exact ⟨witnessAccount (witnessKey 401) witnessVaultData, witnessPoolLookup⟩
  · decide +kernel
  · refine ⟨witnessAccount (witnessKey 401) witnessVaultData, ?_, ?_, ?_, ?_⟩
    · exact witnessPoolLookup
    all_goals decide +kernel
  · decide +kernel
  · exact Or.inr (by decide +kernel)
  · decide +kernel
  · intro k member
    obtain rfl := List.mem_singleton.mp member
    decide +kernel

private def witnessAfter : Chain :=
  executeChainTxnWithCpi witnessBefore (witnessKey 404) PercolatorVault.dispatch witnessMetas
    [witnessKey 403] witnessIx defaultCpiHandler

private theorem witnessChanged : witnessBefore ≠ witnessAfter := by
  have before : vaultTotalPendingShares witnessBefore (witnessKey 401) = 1 := by decide +kernel
  have after : vaultTotalPendingShares witnessAfter (witnessKey 401) = 0 := by decide +kernel
  intro equal
  rw [equal, after] at before
  contradiction

/-- One successful compiled cancellation changes the chain and preserves exactly 1000 dead shares. -/
theorem vault_compiled_trace_witness :
    ∃ (progId vault : Pubkey) (c0 c1 : Chain) (keys : List Pubkey),
      VaultCompiledTraceNoSelf progId c0 c1 ∧ c1 ≠ c0 ∧
      VaultShareLedgerInv progId vault keys 1000 c0 ∧
      VaultShareLedgerInv progId vault keys 1000 c1 ∧
      vaultPendingSum c0 keys = 1 ∧ vaultPendingSum c1 keys = 0 := by
  have ledger := vault_compiled_cancel_preserves (hCpi := defaultCpiHandler) witnessBounds (by decide +kernel)
    (by decide +kernel) witnessInitialLedger
  have trace : VaultCompiledTraceNoSelf (witnessKey 404) witnessBefore witnessAfter :=
    .snoc (.refl _) (.execute _ witnessMetas [witnessKey 403] witnessIx defaultCpiHandler
      witnessBounds witnessEnvironment (by decide +kernel))
  refine ⟨witnessKey 404, witnessKey 401, witnessBefore, witnessAfter, [witnessKey 402],
    trace, Ne.symm witnessChanged, witnessInitialLedger, ledger, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

end Percolator.Verify.TypedShareLedgerVaultWithdrawFinal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedShareLedgerVaultWithdrawFinal."
