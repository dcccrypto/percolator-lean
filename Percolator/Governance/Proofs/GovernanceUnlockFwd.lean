import Percolator.Governance.Audit.Governance
import LeanSVM.Verify.SplExitAuto
import LeanSVM.Verify.ConstructiveExitAuto
import LeanSVM.Verify.HandlerCpiValidate

/-!
# Percolator.Governance.Proofs.GovernanceUnlockFwd

Kernel-checked universal proof of `UnlockVoteCoinsForward` (Op 2 `∀` forward exit liveness):
at `c.slot ≥ escrow.unlockSlot`, owner-signed `UnlockVoteCoins` for any `0 < amount ≤ escrow.amount`
against a funded realm vault succeeds on REAL `Percolator.GovernanceModule.dispatch`, debits
`escrow.amount` by exact `amount` (preserving all other escrow fields), moves exact `amount` from
`vault → ownerTok`, and leaves all other live accounts unchanged.
-/
namespace Percolator.Governance.Proofs

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.ConstructiveExitAuto
open LeanSVM.Verify.SplExitAuto
open Percolator.GovernanceModule
open Percolator.Governance.Impl
open Percolator.Governance.Audit

/-! ### 1. Instruction Encoding Helpers (`unlockVoteIx`) -/

private theorem unlockVoteIx_eq_patch (amount : UInt64) :
    unlockVoteIx amount =
      HandlerContract.patch (ByteArray.mk #[2, 0, 0, 0, 0, 0, 0, 0, 0]) 1 (u64ToLeBytes amount) := by
  unfold unlockVoteIx HandlerContract.patch u64ToLeBytes
  apply congrArg ByteArray.mk
  apply Array.ext
  · rfl
  · intro i hi1 hi2
    have hi9 : i < 9 := by simpa using hi1
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
    | i + 9 => omega

private theorem unlockVoteIx_size (amount : UInt64) : (unlockVoteIx amount).size = 9 := by
  rw [unlockVoteIx_eq_patch, HandlerContract.patch_size]
  rfl

private theorem unlockVoteIx_tag (amount : UInt64) :
    byteArrayRead (unlockVoteIx amount) 0 = 2 := by
  rw [unlockVoteIx_eq_patch]
  rfl

private theorem unlockVoteIx_amount (amount : UInt64) :
    byteArrayReadU64 (unlockVoteIx amount) 1 = amount := by
  rw [unlockVoteIx_eq_patch]
  exact HandlerContract.Contract.byteArrayReadU64_patch_u64 (by decide)

/-! ### 2. Generalized Partial/Full `unlockPrefix` & `handleUnlockVoteCoins` Execution -/

private def uMetas (realm escrow owner ownerTok mint vault escAuth : Pubkey) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨owner, false⟩, ⟨ownerTok, true⟩,
   ⟨mint, false⟩, ⟨vault, true⟩, ⟨escAuth, false⟩, ⟨splTokenProgId, false⟩]

private structure UnlockReadyPartial (pid realm owner mint vault escAuth : Pubkey)
    (realmA escrowA vaultA mintA ownerTokA : ChainAcct)
    (amount : UInt64) (dec bump : UInt8) : Prop where
  realmOwner : realmA.owner = pid
  realmSize : realmA.data.size = 88
  realmMagic : byteArrayReadU32 realmA.data 0 = GOV_REALM_MAGIC
  realmBump : byteArrayRead realmA.data 5 = bump
  realmMint : byteArrayReadPubkey realmA.data 8 = mint
  realmVault : byteArrayReadPubkey realmA.data 56 = vault
  escrowOwner : escrowA.owner = pid
  escrowSize : escrowA.data.size = 88
  escrowMagic : byteArrayReadU32 escrowA.data 0 = GOV_ESCROW_MAGIC
  escrowRealm : byteArrayReadPubkey escrowA.data 8 = realm
  escrowVoter : byteArrayReadPubkey escrowA.data 40 = owner
  amountLe : amount ≤ byteArrayReadU64 escrowA.data 72
  positive : 0 < amount
  spl : SplTransferFacts vaultA mintA ownerTokA mint escAuth amount dec
  pda : pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm bump) (pubkeyToBytes pid) = pubkeyToBytes escAuth
  offCurve : ConcreteIsOffCurvePda escAuth

section UnlockForward

variable {c : Chain} {pid realm escrow owner ownerTok mint vault escAuth : Pubkey}
  {sg : List Pubkey} {ix : ByteArray} {amount : UInt64} {dec bump : UInt8}

local notation "UM" => uMetas realm escrow owner ownerTok mint vault escAuth
local macro "uslot!" : term => `(by simp [uMetas])
local notation:max "UReady" c:max => UnlockReadyPartial pid realm owner mint vault escAuth
  (Chain.acctOrEmpty c realm) (Chain.acctOrEmpty c escrow) (Chain.acctOrEmpty c vault)
  (Chain.acctOrEmpty c mint) (Chain.acctOrEmpty c ownerTok)
local notation "uptr" S:max k:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) k
local notation "udat" S:max k:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) k)
local notation "UD3" => ([⟨1, uslot!⟩, ⟨3, uslot!⟩, ⟨5, uslot!⟩] : List (Fin (List.length UM)))

private theorem unlockPrefix_runs_partial
    (S : LocalTxSetup c UM sg ix pid) (R : UReady c amount dec bump)
    (hOwnerSg : owner ∈ sg)
    (hLen : 9 ≤ ix.size) (hAmtIx : byteArrayReadU64 ix 1 = amount)
    (hDue : byteArrayReadU64 (c.acctOrEmpty escrow).data 80 ≤ c.slot) :
    TxForward.TxExecution (inSpan ((udat S 1) + VoteEscrow.amountOff) 8)
      (unlockPrefix ACC_MEM_LO) S.slots.sPre
      (fun r t =>
        r = (uptr S 7, uptr S 5, uptr S 4, uptr S 3, uptr S 6, amount, dec,
          AccountView.keyPtr (uptr S 0), bump) ∧
        (∃ m sp, t = { S.slots.sPre with mem := m, stackSp := sp }) ∧
        t.stackSp = S.slots.sPre.stackSp - 40 ∧
        t.readU64 ((udat S 1) + VoteEscrow.amountOff) =
          byteArrayReadU64 (c.acctOrEmpty escrow).data 72 - amount) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f7⟩ := And.intro (S.facts 0 uslot!) (And.intro (S.facts 1 uslot!)
    (And.intro (S.facts 2 uslot!) (And.intro (S.facts 3 uslot!) (And.intro (S.facts 4 uslot!)
    (And.intro (S.facts 5 uslot!) (S.facts 7 uslot!))))))
  have z0 {n : Nat} (h : n ≤ 88) : n ≤ (c.acctOrEmpty realm).data.size :=
    Nat.le_trans h (Nat.le_of_eq R.realmSize.symm)
  have z1 {n : Nat} (h : n ≤ 88) : n ≤ (c.acctOrEmpty escrow).data.size :=
    Nat.le_trans h (Nat.le_of_eq R.escrowSize.symm)
  have z3 {n : Nat} (h : n ≤ 165) : n ≤ (c.acctOrEmpty ownerTok).data.size :=
    Nat.le_trans h (Nat.le_of_eq R.spl.dstSize.symm)
  have hp := TxForward.fwd_parseIxOnly S.slots
  have len9 : (TxBuilderAuto.ixSlice S.slots).len ≥ 9 := UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ hLen)
  have g1 : (decide (UInt64.ofNat (UM).length ≥ 8) &&
      decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9)) = true := by
    simpa [uMetas] using len9
  have word : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = amount :=
    (S.ixWord 1 hLen).trans hAmtIx
  have nc (i : Nat) (hi : i < (UM).length) : TxForward.TxExecState (fun _ => False)
      (AccountView.nextCursor (S.slots.slotPtr i)) S.slots.sPre (S.slots.slotPtr (i + 1)) S.slots.sPre :=
    TxForward.fwd_nextCursor S.slots hi
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := And.intro (nc 0 uslot!) (And.intro (nc 1 uslot!)
    (And.intro (nc 2 uslot!) (And.intro (nc 3 uslot!) (And.intro (nc 4 uslot!)
    (And.intro (nc 5 uslot!) (nc 6 uslot!))))))
  have nd (i : Nat) (hi : i < (UM).length) :
      (S.slots.sPre.readU8 (S.slots.slotPtr i) == ABI.nonDupMarker) = true :=
    beq_iff_eq.mpr (S.facts i hi).marker
  obtain ⟨nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩ := And.intro (nd 0 uslot!) (And.intro (nd 1 uslot!)
    (And.intro (nd 2 uslot!) (And.intro (nd 3 uslot!) (And.intro (nd 4 uslot!)
    (And.intro (nd 5 uslot!) (And.intro (nd 6 uslot!) (nd 7 uslot!)))))))
  clear nc nd
  simp only [Nat.reduceAdd] at n0 n1 n2 n3 n4 n5 n6
  have ow0 := decide_eq_true (f0.owned R.realmOwner)
  have ow1 := decide_eq_true (f1.owned R.escrowOwner)
  have dl0 : (S.slots.sPre.readU64 ((uptr S 0) + ABI.accDataLenOffset) == GovRealm.size) = true :=
    beq_iff_eq.mpr (f0.dataLen.trans (congrArg UInt64.ofNat R.realmSize))
  have dl1 : (S.slots.sPre.readU64 ((uptr S 1) + ABI.accDataLenOffset) == VoteEscrow.size) = true :=
    beq_iff_eq.mpr (f1.dataLen.trans (congrArg UInt64.ofNat R.escrowSize))
  have dl3 : (S.slots.sPre.readU64 ((uptr S 3) + ABI.accDataLenOffset) == 165) = true :=
    beq_iff_eq.mpr (f3.dataLen.trans (congrArg UInt64.ofNat R.spl.dstSize))
  have mg0 : (S.slots.sPre.readU32 ((udat S 0) + 0) == GOV_REALM_MAGIC) = true :=
    beq_iff_eq.mpr ((f0.readU32 0 (z0 (by decide))).trans R.realmMagic)
  have mg1 : (S.slots.sPre.readU32 ((udat S 1) + 0) == GOV_ESCROW_MAGIC) = true :=
    beq_iff_eq.mpr ((f1.readU32 0 (z1 (by decide))).trans R.escrowMagic)
  have sg2 : (S.slots.sPre.readU8 ((uptr S 2) + ABI.accIsSignerOffset) != 0) = true :=
    bne_iff_ne.mpr (f2.signer_ne hOwnerSg)
  have wr1 : (S.slots.sPre.readU8 ((uptr S 1) + ABI.accIsWritableOffset) != 0) = true :=
    bne_iff_ne.mpr (f1.writable_ne (S.metaWritable ⟨1, uslot!⟩ rfl))
  have tk7 : readPubkey S.slots.sPre (AccountView.keyPtr (uptr S 7)) =
      { w0 := CPI.TOKEN_PROG_W0, w1 := CPI.TOKEN_PROG_W1,
        w2 := CPI.TOKEN_PROG_W2, w3 := CPI.TOKEN_PROG_W3 } := f7.key
  have ke1 : readPubkey S.slots.sPre ((udat S 1) + VoteEscrow.realmOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (uptr S 0)) :=
    ((f1.readPubkey 8 (z1 (by decide))).trans R.escrowRealm).trans f0.key.symm
  have ke2 : readPubkey S.slots.sPre ((udat S 1) + VoteEscrow.ownerOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (uptr S 2)) :=
    ((f1.readPubkey 40 (z1 (by decide))).trans R.escrowVoter).trans f2.key.symm
  have ke3 : readPubkey S.slots.sPre ((udat S 0) + GovRealm.mintOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (uptr S 4)) :=
    ((f0.readPubkey 8 (z0 (by decide))).trans R.realmMint).trans f4.key.symm
  have ke4 : readPubkey S.slots.sPre ((udat S 0) + GovRealm.escrowVaultOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (uptr S 5)) :=
    ((f0.readPubkey 56 (z0 (by decide))).trans R.realmVault).trans f5.key.symm
  have kn : (!decide (readPubkey S.slots.sPre (AccountView.keyPtr (uptr S 5)) =
      readPubkey S.slots.sPre (AccountView.keyPtr (uptr S 3)))) = true :=
    (Bool.not_eq_true' _).mpr (decide_eq_false fun h => S.key_ne (i := ⟨5, uslot!⟩) (j := ⟨3, uslot!⟩)
      (Fin.ne_of_val_ne (Nat.succ_ne_succ_iff.mpr (by decide)))
      ((f5.key.symm.trans h).trans f3.key))
  have ow3 : decide (readPubkey S.slots.sPre (AccountView.ownerPtr (uptr S 3)) =
      readPubkey S.slots.sPre (AccountView.keyPtr (uptr S 7))) = true :=
    decide_eq_true ((f3.owner.trans R.spl.dstOwner).trans f7.key.symm)
  have mt3 : decide (readPubkey S.slots.sPre (udat S 3) =
      readPubkey S.slots.sPre (AccountView.keyPtr (uptr S 4))) = true :=
    decide_eq_true (((u64_add_0 _ ▸ f3.readPubkey 0 (z3 (by decide))).trans R.spl.dstMint).trans f4.key.symm)
  have in3 : (S.slots.sPre.readU8 ((udat S 3) + 108) == 1) = true :=
    beq_iff_eq.mpr ((f3.readU8 108 (z3 (by decide))).trans R.spl.dstInit)
  have am : decide (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) > 0) = true :=
    decide_eq_true (word.symm ▸ R.positive)
  have lk : decide (S.slots.sPre.slot ≥ S.slots.sPre.readU64 ((udat S 1) + VoteEscrow.unlockSlotOff)) = true :=
    decide_eq_true ((f1.readU64 80 (z1 (by decide))).symm ▸ hDue)
  have held : S.slots.sPre.readU64 ((udat S 1) + VoteEscrow.amountOff) =
      byteArrayReadU64 (c.acctOrEmpty escrow).data 72 :=
    f1.readU64 72 (z1 (by decide))
  have sb : (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1)).toNat ≤
      (S.slots.sPre.readU64 ((udat S 1) + VoteEscrow.amountOff)).toNat := by
    rw [word, held]
    exact UInt64.le_iff_toNat_le.mp R.amountLe
  have g := f1.field (off := 72) (w := 8) (z1 (by decide))
  have dc : S.slots.sPre.readU8 ((udat S 4) + 44) = dec :=
    (f4.readU8 44 (Nat.le_trans (by decide) (Nat.le_of_eq R.spl.mintSize.symm))).trans R.spl.mintDecimals
  have bp : S.slots.sPre.readU8 ((udat S 0) + GovRealm.escAuthBumpOff) = bump :=
    (f0.readU8 5 (z0 (by decide))).trans R.realmBump
  have clk := clock_plain S.slots.sPre (S.room (by decide)) (stack_aligned S)
  clear f0 f1 f2 f3 f4 f5 f7 z0 z1 z3
  unfold unlockPrefix
  generalize TxSlotBundle.slotPtr (LocalTxSetup.slots S) 0 = a₀ at *
  generalize TxSlotBundle.slotPtr (LocalTxSetup.slots S) 1 = a₁ at *
  generalize TxSlotBundle.slotPtr (LocalTxSetup.slots S) 2 = a₂ at *
  generalize TxSlotBundle.slotPtr (LocalTxSetup.slots S) 3 = a₃ at *
  generalize TxSlotBundle.slotPtr (LocalTxSetup.slots S) 4 = a₄ at *
  generalize TxSlotBundle.slotPtr (LocalTxSetup.slots S) 5 = a₅ at *
  generalize TxSlotBundle.slotPtr (LocalTxSetup.slots S) 6 = a₆ at *
  generalize TxSlotBundle.slotPtr (LocalTxSetup.slots S) 7 = a₇ at *
  svm_chain_fwd S using [hp, n0, n1, n2, n3, n4, n5, n6, clk]
  obtain ⟨m, rfl⟩ := ‹∃ m, _ = _›
  rw [word, dc, bp, held]
  exact ⟨rfl, ⟨_, _, rfl⟩, rfl, SvmState.readU64_writeU64_same _ _ _⟩

private theorem unlock_runs_partial
    (S : LocalTxSetup c UM sg ix pid) (R : UReady c amount dec bump)
    (hOwnerSg : owner ∈ sg)
    (hLen : 9 ≤ ix.size) (hAmtIx : byteArrayReadU64 ix 1 = amount)
    (hDue : byteArrayReadU64 (c.acctOrEmpty escrow).data 80 ≤ c.slot) :
    TxForward.TxExecution (fun x => inSpan ((udat S 1) + 72) 8 x ∨
        inSpan ((udat S 5) + 64) 8 x ∨ inSpan ((udat S 3) + 64) 8 x)
      (handleUnlockVoteCoins ACC_MEM_LO) S.slots.sPre
      (fun _ u =>
        u.readU64 ((udat S 1) + 72) = byteArrayReadU64 (c.acctOrEmpty escrow).data 72 - amount ∧
        splBalance u (uptr S 3) = splBalance S.slots.sPre (uptr S 3) + amount ∧
        splBalance u (uptr S 5) = splBalance S.slots.sPre (uptr S 5) - amount) := by
  obtain ⟨_, t, e₁, rfl, ⟨m, sp₀, plain⟩, sp, hAmt⟩ :=
    unlockPrefix_runs_partial S R hOwnerSg hLen hAmtIx hDue
  have f1 := S.facts 1 uslot!
  have z1 : 72 + 8 ≤ (S.slots.acct ⟨1, uslot!⟩).data.size :=
    Nat.le_trans (by decide) (Nat.le_of_eq R.escrowSize.symm)
  have s5 : (S.slots.acct ⟨5, uslot!⟩).data.size = 165 := R.spl.srcSize
  have s3 : (S.slots.acct ⟨3, uslot!⟩).data.size = 165 := R.spl.dstSize
  have s4 : (S.slots.acct ⟨4, uslot!⟩).data.size = 82 := R.spl.mintSize
  have own (x : Ptr) (hx : inSpan ((udat S 1) + VoteEscrow.amountOff) 8 x)
      {d : List (Fin (List.length UM))} (hd : ⟨1, uslot!⟩ ∈ d) : dirtyData S.slots d x :=
    WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨1, uslot!⟩) hd rfl (off := 72) (w := 8)
      (Nat.le_trans z1 (Nat.le_add_right _ _)) hx
  have frame : MemStackOr S.slots.sPre t (dirtyData S.slots [⟨1, uslot!⟩]) :=
    e₁.mem.weaken fun x hx => own x hx (List.mem_singleton_self _)
  have I := (S.transferInputs (tok := ⟨7, uslot!⟩) (src := ⟨5, uslot!⟩) (mint := ⟨4, uslot!⟩)
    (dst := ⟨3, uslot!⟩) (auth := ⟨6, uslot!⟩) (by simp)
    (S.metaWritable ⟨5, uslot!⟩ rfl) (S.metaWritable ⟨3, uslot!⟩ rfl) rfl rfl rfl R.spl).toGeneral
    (S.slotSpanDisjoint (i := ⟨5, uslot!⟩) (j := ⟨4, uslot!⟩) (by simp)
      (by simp [slotSize, s5]) (by simp [slotSize, s4]))
    (S.slotSpanDisjoint (i := ⟨3, uslot!⟩) (j := ⟨4, uslot!⟩) (by simp)
      (by simp [slotSize, s3]) (by simp [slotSize, s4]))
  have J := transferInputs_after S I R.spl.srcNonExec R.spl.dstNonExec plain frame (by simp)
  have room : StackRoom t 449 := by
    rw [StackRoom, sp, show S.slots.sPre.stackSp = STACK_MEM_HI from rfl]
    decide
  have seed : readPubkey t (AccountView.keyPtr (uptr S 0)) = realm :=
    key_after S frame (i := ⟨0, uslot!⟩) (by simp)
  have auth : accKey t (uptr S 6) = escAuth :=
    key_after S frame (i := ⟨6, uslot!⟩) (by simp)
  have caller : t.callerProgramId = pubkeyToBytes pid := congrArg SvmState.callerProgramId plain
  obtain ⟨⟨⟩, u, e₂, debit, credit⟩ := tokenTransferCheckedSigned_succeeds_general
    (tag := TAG_GOV_ESCROW) (bump := bump) J room
    (inAccMem_iff_spanValid.mpr (S.facts 0 uslot!).keySpan)
    (caller ▸ (rfl : (pubkeyToBytes pid).length = 32))
    (by
      rw [seed, caller, auth]
      exact R.pda)
    (auth.symm ▸ R.offCurve)
  have fld := f1.field (off := 72) (w := 8) z1
  have w64 : (64 : UInt64).toNat + (8 : UInt64).toNat = 72 := rfl
  have d5 : spansDisjoint ((udat S 1) + 72) 8 ((udat S 5) + 64) 8 :=
    S.dataDisjoint (i := ⟨1, uslot!⟩) (j := ⟨5, uslot!⟩) (by simp)
      (Nat.le_trans z1 (Nat.le_add_right _ _)) (by omega)
  have d3 : spansDisjoint ((udat S 1) + 72) 8 ((udat S 3) + 64) 8 :=
    S.dataDisjoint (i := ⟨1, uslot!⟩) (j := ⟨3, uslot!⟩) (by simp)
      (Nat.le_trans z1 (Nat.le_add_right _ _)) (by omega)
  refine ⟨(), u, TxForward.fwd_bind e₁ e₂, ?_,
    credit.trans (congrArg (· + amount) (readU64_after S frame (i := ⟨3, uslot!⟩) (by simp) (by decide))),
    debit.trans (congrArg (· - amount) (readU64_after S frame (i := ⟨5, uslot!⟩) (by simp) (by decide)))⟩
  refine (readU64_outside_writes e₂.mem
    ⟨fld.2.2, Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_eq fld.1) 8) ?_⟩
    fun x hx hw => ?_).trans hAmt
  · have := (f1.spanValid (w := 88) (Nat.le_of_eq R.escrowSize.symm)).2
    have : (88 : UInt64).toNat = 88 := rfl
    have : (72 : UInt64).toNat = 72 := rfl
    omega
  · replace hw : inSpan ((udat S 5) + 64) 8 x ∨ inSpan ((udat S 3) + 64) 8 x := hw
    unfold spansDisjoint at d5 d3
    unfold inSpan at hx hw
    omega

private theorem metaIsWritable_of_nodup_at {ms : List TxAccMeta}
    (hNd : (ms.map TxAccMeta.key).Nodup) (i : Fin ms.length) :
    metaIsWritable ms (ms[i.val]'i.isLt).key = (ms[i.val]'i.isLt).isWritable := by
  unfold metaIsWritable
  cases hW : (ms[i.val]'i.isLt).isWritable with
  | true =>
    rw [List.any_eq_true]
    exact ⟨ms[i.val]'i.isLt, List.getElem_mem i.isLt, by simp [hW]⟩
  | false =>
    rw [List.any_eq_false]
    intro m hm
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
    by_cases hji : j = i.val
    · subst hji
      simp [hW]
    · have hPw := List.pairwise_iff_getElem.mp hNd
      have hNe : (ms[j]'hj).key ≠ (ms[i.val]'i.isLt).key := by
        rcases Nat.lt_or_gt_of_ne hji with hLt | hGt
        · have h := hPw j i.val (by simp [hj]) (by simp [i.isLt]) hLt
          simp only [List.getElem_map] at h
          exact h
        · have h := hPw i.val j (by simp [i.isLt]) (by simp [hj]) hGt
          simp only [List.getElem_map] at h
          exact Ne.symm h
      simp [hNe]

private theorem unlock_dispatch_exec_partial
    (S : LocalTxSetup c UM sg ix pid) (R : UReady c amount dec bump)
    (hOwnerSg : owner ∈ sg)
    (hTag : byteArrayRead ix 0 = 2) (hLen : 9 ≤ ix.size) (hAmtIx : byteArrayReadU64 ix 1 = amount)
    (hDue : byteArrayReadU64 (c.acctOrEmpty escrow).data 80 ≤ c.slot) :
    TxForward.TxExecution (fun x => inSpan ((udat S 1) + 72) 8 x ∨
        inSpan ((udat S 5) + 64) 8 x ∨ inSpan ((udat S 3) + 64) 8 x)
      (GovernanceModule.dispatch ACC_MEM_LO) S.slots.sPre (fun _ u =>
        u.readU64 ((udat S 1) + 72) = byteArrayReadU64 (c.acctOrEmpty escrow).data 72 - amount ∧
        splBalance u (uptr S 3) = splBalance S.slots.sPre (uptr S 3) + amount ∧
        splBalance u (uptr S 5) = splBalance S.slots.sPre (uptr S 5) - amount) := by
  have run := unlock_runs_partial S R hOwnerSg hLen hAmtIx hDue
  have hp := TxForward.fwd_parseIxOnly S.slots
  have g0 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 1) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ Nat.le_trans (by decide) hLen))
  have pos : 0 < ix.size := Nat.lt_of_lt_of_le (by decide) hLen
  have op0 := S.ixTag_ne 0 pos hTag (w := 0) (by decide)
  have op1 := S.ixTag_ne 0 pos hTag (w := 1) (by decide)
  have op2 := S.ixTag 0 pos hTag
  unfold GovernanceModule.dispatch
  svm_chain_fwd S using [hp, run]

private theorem unlock_liveWr
    (S : LocalTxSetup c UM sg ix pid)
    (hELam : (c.acctOrEmpty escrow).lamports ≠ 0)
    (hVLam : (c.acctOrEmpty vault).lamports ≠ 0)
    (hTLam : (c.acctOrEmpty ownerTok).lamports ≠ 0) :
    ∀ i : Fin (UM).length, metaIsWritable UM (S.slots.key i) = true →
      (S.slots.acct i).lamports ≠ 0 := by
  intro i hWr
  have hAt := metaIsWritable_of_nodup_at S.keys i
  change metaIsWritable UM ((UM)[i.val]'i.isLt).key = true at hWr
  rw [hAt] at hWr
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => exact Bool.noConfusion hWr
  | 1 => exact hELam
  | 2 => exact Bool.noConfusion hWr
  | 3 => exact hTLam
  | 4 => exact Bool.noConfusion hWr
  | 5 => exact hVLam
  | 6 => exact Bool.noConfusion hWr
  | 7 => exact Bool.noConfusion hWr
  | v + 8 =>
    simp [uMetas] at hv
    omega

private theorem unlock_dirty_subset
    (S : LocalTxSetup c UM sg ix pid) (R : UReady c amount dec bump) :
    ∀ x, (inSpan ((udat S 1) + 72) 8 x ∨ inSpan ((udat S 5) + 64) 8 x ∨
      inSpan ((udat S 3) + 64) 8 x) → dirtyData S.slots UD3 x := by
  have z1Full : 88 ≤ (S.slots.acct ⟨1, uslot!⟩).data.size := Nat.le_of_eq R.escrowSize.symm
  have s5 : (S.slots.acct ⟨5, uslot!⟩).data.size = 165 := R.spl.srcSize
  have s3 : (S.slots.acct ⟨3, uslot!⟩).data.size = 165 := R.spl.dstSize
  have w72 : (72 : UInt64).toNat + (8 : UInt64).toNat = 80 := rfl
  have w64 : (64 : UInt64).toNat + (8 : UInt64).toNat = 72 := rfl
  intro x hx
  rcases hx with h1 | h5 | h3
  · exact WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨1, uslot!⟩) (by simp) rfl
      (off := 72) (w := 8) (by omega) h1
  · exact S.transferWrites_dirty (src := ⟨5, uslot!⟩) (dst := ⟨3, uslot!⟩) (by simp) (by simp)
      (by omega) (by omega) x (.inl h5)
  · exact S.transferWrites_dirty (src := ⟨5, uslot!⟩) (dst := ⟨3, uslot!⟩) (by simp) (by simp)
      (by omega) (by omega) x (.inr h3)

private theorem not_inSpan_of_disjoint {a1 w1 a2 w2 x : UInt64}
    (hD : spansDisjoint a1 w1 a2 w2) (h1 : inSpan a1 w1 x) : ¬ inSpan a2 w2 x := by
  intro h2
  unfold spansDisjoint at hD
  unfold inSpan at h1 h2
  omega

private theorem not_inStack_of_stackHi {a w x : UInt64}
    (hLo : STACK_MEM_HI.toNat ≤ a.toNat) (h1 : inSpan a w x) : ¬ x.toNat < STACK_MEM_HI.toNat := by
  unfold inSpan at h1
  omega

private theorem unlock_keep88_of_mem
    (S : LocalTxSetup c UM sg ix pid) (R : UReady c amount dec bump) {u : SvmState}
    (hMem : MemStackOr S.slots.sPre u (fun x => inSpan ((udat S 1) + 72) 8 x ∨
      inSpan ((udat S 5) + 64) 8 x ∨ inSpan ((udat S 3) + 64) 8 x)) :
    ∀ x, inSpan (udat S 1) 88 x → ¬ inSpan ((udat S 1) + 72) 8 x → u.mem x = S.slots.sPre.mem x := by
  have z1Full : 88 ≤ (S.slots.acct ⟨1, uslot!⟩).data.size := Nat.le_of_eq R.escrowSize.symm
  have s5 : (S.slots.acct ⟨5, uslot!⟩).data.size = 165 := R.spl.srcSize
  have s3 : (S.slots.acct ⟨3, uslot!⟩).data.size = 165 := R.spl.dstSize
  have w0 : (0 : UInt64).toNat + (88 : UInt64).toNat = 88 := rfl
  have w64 : (64 : UInt64).toNat + (8 : UInt64).toNat = 72 := rfl
  have sv1 := (S.facts 1 uslot!).spanValid (w := 88) z1Full
  have d15 : spansDisjoint (udat S 1) 88 ((udat S 5) + 64) 8 := by
    have h := S.dataDisjoint (i := ⟨1, uslot!⟩) (j := ⟨5, uslot!⟩) (by simp)
      (oi := 0) (wi := 88) (oj := 64) (wj := 8) (by omega) (by omega)
    simpa only [UInt64.add_zero] using h
  have d13 : spansDisjoint (udat S 1) 88 ((udat S 3) + 64) 8 := by
    have h := S.dataDisjoint (i := ⟨1, uslot!⟩) (j := ⟨3, uslot!⟩) (by simp)
      (oi := 0) (wi := 88) (oj := 64) (wj := 8) (by omega) (by omega)
    simpa only [UInt64.add_zero] using h
  intro x hx88 hNotAmt
  refine hMem x fun hSR => hSR.elim (not_inStack_of_stackHi sv1.1 hx88) fun hW => ?_
  rcases hW with h1 | h5 | h3
  · exact hNotAmt h1
  · exact not_inSpan_of_disjoint d15 hx88 h5
  · exact not_inSpan_of_disjoint d13 hx88 h3

private theorem unlock_dispatch_step_partial
    (S : LocalTxSetup c UM sg ix pid) (R : UReady c amount dec bump)
    (hOwnerSg : owner ∈ sg)
    (hTag : byteArrayRead ix 0 = 2) (hLen : 9 ≤ ix.size) (hAmtIx : byteArrayReadU64 ix 1 = amount)
    (hDue : byteArrayReadU64 (c.acctOrEmpty escrow).data 80 ≤ c.slot)
    (hELam : (c.acctOrEmpty escrow).lamports ≠ 0)
    (hVLam : (c.acctOrEmpty vault).lamports ≠ 0)
    (hTLam : (c.acctOrEmpty ownerTok).lamports ≠ 0) :
    let P : AgavePolicy := {
      isOffCurve := fun _ => False, isProgPda := fun _ => False,
      allowedSigners := fun _ => True, allowedInboundPdas := fun _ => True }
    ∃ u, ExitStep P pid GovernanceModule.dispatch S UD3 u ∧
      u.readU64 ((udat S 1) + 72) = byteArrayReadU64 (c.acctOrEmpty escrow).data 72 - amount ∧
      (∀ x, inSpan (udat S 1) 88 x → ¬ inSpan ((udat S 1) + 72) 8 x → u.mem x = S.slots.sPre.mem x) ∧
      splBalance u (uptr S 3) = splBalance S.slots.sPre (uptr S 3) + amount ∧
      splBalance u (uptr S 5) = splBalance S.slots.sPre (uptr S 5) - amount := by
  intro P
  obtain ⟨⟨⟩, u, eDisp, hAmt, hCred, hDeb⟩ :=
    unlock_dispatch_exec_partial S R hOwnerSg hTag hLen hAmtIx hDue
  have hSigned : P.Signed sg := fun _ _ => ⟨trivial, not_false⟩
  have hStep : ExitStep P pid GovernanceModule.dispatch S UD3 u :=
    ⟨constructive_local_step S hSigned eDisp.run
      (eDisp.mem.weaken (unlock_dirty_subset S R))
      (by svm_slots_writable) (unlock_liveWr S hELam hVLam hTLam), eDisp.run⟩
  exact ⟨u, hStep, hAmt, unlock_keep88_of_mem S R eDisp.mem, hCred, hDeb⟩

end UnlockForward

/-! ### 3. Main Theorem (`UnlockVoteCoinsForward`) -/

private theorem readU32_eq_of_span {s u : SvmState} {p : Ptr}
    (hNW : p.toNat + 4 < 2 ^ 64)
    (h : ∀ x, inSpan p 4 x → u.mem x = s.mem x) :
    u.readU32 p = s.readU32 p := by
  have hi : ∀ i : UInt64, i.toNat < 4 → u.mem (p + i) = s.mem (p + i) := by
    intro i hi
    apply h
    unfold inSpan
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have : (4 : UInt64).toNat = 4 := rfl
    omega
  unfold SvmState.readU32
  have h0 : u.mem p = s.mem p := by
    have := hi 0 (by decide)
    simpa using this
  rw [h0, hi 1 (by decide), hi 2 (by decide), hi 3 (by decide)]

private theorem readU64_eq_of_span {s u : SvmState} {p : Ptr}
    (hNW : p.toNat + 8 < 2 ^ 64)
    (h : ∀ x, inSpan p 8 x → u.mem x = s.mem x) :
    u.readU64 p = s.readU64 p := by
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hP4 : (p + 4).toNat = p.toNat + 4 := by
    rw [UInt64.toNat_add, h4, Nat.mod_eq_of_lt (by omega)]
  unfold SvmState.readU64
  have hLo : u.readU32 p = s.readU32 p :=
    readU32_eq_of_span (by omega) fun x hx => h x (by
      unfold inSpan at hx ⊢
      omega)
  have hHi : u.readU32 (p + 4) = s.readU32 (p + 4) :=
    readU32_eq_of_span (by omega) fun x hx => h x (by
      unfold inSpan at hx ⊢
      rw [hP4] at hx
      omega)
  rw [hLo, hHi]

private theorem readPubkey_eq_of_span {s u : SvmState} {p : Ptr}
    (hNW : p.toNat + 32 < 2 ^ 64)
    (h : ∀ x, inSpan p 32 x → u.mem x = s.mem x) :
    readPubkey u p = readPubkey s p := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hW : ∀ off : UInt64, off.toNat + 8 ≤ 32 → u.readU64 (p + off) = s.readU64 (p + off) := by
    intro off hFit
    have hP : (p + off).toNat = p.toNat + off.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact readU64_eq_of_span (by omega) fun x hx => h x (by
      unfold inSpan at hx ⊢
      rw [hP] at hx
      omega)
  unfold readPubkey
  have h0 : u.readU64 p = s.readU64 p := by
    have := hW 0 (by decide)
    simpa using this
  rw [h0, hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]

private theorem exitStep_readU32 {P : AgavePolicy} {pid : Pubkey} {prog : SvmProgram}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {S : LocalTxSetup c ms sg ix pid} {dirty : List (Fin ms.length)} {t : SvmState}
    (p : ExitStep P pid prog S dirty t)
    (i : Fin ms.length) (key : Pubkey) (off : UInt64) (fit : off.toNat + 4 ≤ (S.slots.acct i).data.size)
    (hk : S.slots.key i = key := by rfl) (hw : (ms[i.val]'i.isLt).isWritable = true := by rfl) :
    byteArrayReadU32 ((commitTx c ms sg t).acctOrEmpty key).data off.toNat =
      t.readU32 (AccountView.dataPtr (S.slots.slotPtr i) + off) :=
  hk ▸ TxForward.commitSlot_readU32 (p.readback (S.metaWritable i hw)) fit

private theorem exitStep_readPubkey {P : AgavePolicy} {pid : Pubkey} {prog : SvmProgram}
    {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {S : LocalTxSetup c ms sg ix pid} {dirty : List (Fin ms.length)} {t : SvmState}
    (p : ExitStep P pid prog S dirty t)
    (i : Fin ms.length) (key : Pubkey) (off : UInt64) (fit : off.toNat + 32 ≤ (S.slots.acct i).data.size)
    (hk : S.slots.key i = key := by rfl) (hw : (ms[i.val]'i.isLt).isWritable = true := by rfl) :
    byteArrayReadPubkey ((commitTx c ms sg t).acctOrEmpty key).data off.toNat =
      readPubkey t (AccountView.dataPtr (S.slots.slotPtr i) + off) :=
  hk ▸ TxForward.commitSlot_readPubkey (p.readback (S.metaWritable i hw)) fit

private theorem unlock_forward_ix
    {c : Chain} {pid realm escrow owner ownerTok mint vault escAuth : Pubkey}
    {sg : List Pubkey} {ix : ByteArray} {amount : UInt64} {dec bump : UInt8}
    (S : LocalTxSetup c (uMetas realm escrow owner ownerTok mint vault escAuth) sg ix pid)
    (R : UnlockReadyPartial pid realm owner mint vault escAuth
      (c.acctOrEmpty realm) (c.acctOrEmpty escrow) (c.acctOrEmpty vault)
      (c.acctOrEmpty mint) (c.acctOrEmpty ownerTok) amount dec bump)
    (hOwnerSg : owner ∈ sg)
    (hTag : byteArrayRead ix 0 = 2) (hLen : 9 ≤ ix.size) (hAmtIx : byteArrayReadU64 ix 1 = amount)
    (hDue : byteArrayReadU64 (c.acctOrEmpty escrow).data 80 ≤ c.slot)
    (hELam : (c.acctOrEmpty escrow).lamports ≠ 0)
    (hVLam : (c.acctOrEmpty vault).lamports ≠ 0)
    (hTLam : (c.acctOrEmpty ownerTok).lamports ≠ 0) :
    let ms := uMetas realm escrow owner ownerTok mint vault escAuth
    let e0 := VoteEscrow.readBytes (c.acctOrEmpty escrow).data
    let c' := runGov c pid ms sg ix
    govOk c pid ms sg ix = true ∧
    (∃ e', c'.accts escrow = some e' ∧
      e'.owner = pid ∧ e'.data.size = VoteEscrow.size.toNat ∧
      VoteEscrow.readBytes e'.data = { e0 with amount := e0.amount - amount }) ∧
    (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - amount ∧
    (c'.acctOrEmpty ownerTok).splAmount = (c.acctOrEmpty ownerTok).splAmount + amount ∧
    (∀ k a, k ≠ escrow → k ≠ vault → k ≠ ownerTok →
      c.accts k = some a → a.lamports ≠ 0 → c'.accts k = some a) := by
  intro ms e0 c'
  obtain ⟨u, hStep, hAmt, hKeep88, hCred, hDeb⟩ :=
    unlock_dispatch_step_partial S R hOwnerSg hTag hLen hAmtIx hDue hELam hVLam hTLam
  have hSPre : S.slots.sPre = serializeTx c ms sg ix pid := rfl
  have hOk : govOk c pid ms sg ix = true := by
    unfold govOk
    rw [← hSPre, hStep.run]
    rfl
  have hExec : c' = commitTx c ms sg u := hStep.exec
  have hi1 : 1 < ms.length := by simp [ms, uMetas]
  have hi3 : 3 < ms.length := by simp [ms, uMetas]
  have hi5 : 5 < ms.length := by simp [ms, uMetas]
  have hRb1 := hStep.readback (S.metaWritable ⟨1, hi1⟩ rfl)
  have hF1 := S.facts 1 hi1
  have z1 : 88 ≤ (S.slots.acct ⟨1, hi1⟩).data.size := Nat.le_of_eq R.escrowSize.symm
  have sv1 := hF1.spanValid (w := 88) z1
  have z3 : 72 ≤ (S.slots.acct ⟨3, hi3⟩).data.size :=
    Nat.le_trans (by decide) (Nat.le_of_eq R.spl.dstSize.symm)
  have z5 : 72 ≤ (S.slots.acct ⟨5, hi5⟩).data.size :=
    Nat.le_trans (by decide) (Nat.le_of_eq R.spl.srcSize.symm)
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  have h80 : (80 : UInt64).toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hFld72 := hF1.field (off := 72) (w := 8) (by omega)
  refine ⟨hOk, ?_, ?_, ?_, ?_⟩
  · rw [hExec]
    refine ⟨(commitTx c ms sg u).acctOrEmpty escrow, hRb1.lookup, ?_, ?_, ?_⟩
    · exact (hStep.shape escrow).owner.trans R.escrowOwner
    · exact (hStep.shape escrow).size.trans R.escrowSize
    · have hMag : byteArrayReadU32 ((commitTx c ms sg u).acctOrEmpty escrow).data
          VoteEscrow.magicOff.toNat = e0.magic := by
        have hR := exitStep_readU32 hStep ⟨1, hi1⟩ escrow 0 (by omega)
        rw [hR]
        have hEq : u.readU32 (AccountView.dataPtr (S.slots.slotPtr 1) + 0) =
            S.slots.sPre.readU32 (AccountView.dataPtr (S.slots.slotPtr 1) + 0) := by
          simp only [UInt64.add_zero]
          exact readU32_eq_of_span (by
            have := sv1.2
            omega) fun x hx => hKeep88 x (by
            unfold inSpan at hx ⊢
            omega) (by
            unfold inSpan at hx ⊢
            have := hFld72.1
            omega)
        exact hEq.trans (hF1.readU32 0 (by omega))
      have hRl : byteArrayReadPubkey ((commitTx c ms sg u).acctOrEmpty escrow).data
          VoteEscrow.realmOff.toNat = e0.realm := by
        have hR := exitStep_readPubkey hStep ⟨1, hi1⟩ escrow 8 (by omega)
        rw [hR]
        have hFld := hF1.field (off := 8) (w := 32) (by omega)
        have hEq : readPubkey u (AccountView.dataPtr (S.slots.slotPtr 1) + 8) =
            readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 1) + 8) :=
          readPubkey_eq_of_span (by
            have := hFld.1
            have := sv1.2
            omega) fun x hx => hKeep88 x (by
            unfold inSpan at hx ⊢
            have := hFld.1
            omega) (by
            unfold inSpan at hx ⊢
            have := hFld.1
            have := hFld72.1
            omega)
        exact hEq.trans (hF1.readPubkey 8 (by omega))
      have hOw : byteArrayReadPubkey ((commitTx c ms sg u).acctOrEmpty escrow).data
          VoteEscrow.ownerOff.toNat = e0.owner := by
        have hR := exitStep_readPubkey hStep ⟨1, hi1⟩ escrow 40 (by omega)
        rw [hR]
        have hFld := hF1.field (off := 40) (w := 32) (by omega)
        have hEq : readPubkey u (AccountView.dataPtr (S.slots.slotPtr 1) + 40) =
            readPubkey S.slots.sPre (AccountView.dataPtr (S.slots.slotPtr 1) + 40) :=
          readPubkey_eq_of_span (by
            have := hFld.1
            have := sv1.2
            omega) fun x hx => hKeep88 x (by
            unfold inSpan at hx ⊢
            have := hFld.1
            omega) (by
            unfold inSpan at hx ⊢
            have := hFld.1
            have := hFld72.1
            omega)
        exact hEq.trans (hF1.readPubkey 40 (by omega))
      have hAm : byteArrayReadU64 ((commitTx c ms sg u).acctOrEmpty escrow).data
          VoteEscrow.amountOff.toNat = e0.amount - amount :=
        (hStep.readU64 ⟨1, hi1⟩ escrow 72 (by omega)).trans hAmt
      have hUl : byteArrayReadU64 ((commitTx c ms sg u).acctOrEmpty escrow).data
          VoteEscrow.unlockSlotOff.toNat = e0.unlockSlot := by
        have hR := hStep.readU64 ⟨1, hi1⟩ escrow 80 (by omega)
        rw [hR]
        have hFld := hF1.field (off := 80) (w := 8) (by omega)
        have hEq : u.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + 80) =
            S.slots.sPre.readU64 (AccountView.dataPtr (S.slots.slotPtr 1) + 80) :=
          readU64_eq_of_span (by
            have := hFld.1
            have := sv1.2
            omega) fun x hx => hKeep88 x (by
            unfold inSpan at hx ⊢
            have := hFld.1
            omega) (by
            unfold inSpan at hx ⊢
            have := hFld.1
            have := hFld72.1
            omega)
        exact hEq.trans (hF1.readU64 80 (by omega))
      unfold VoteEscrow.readBytes
      rw [hMag, hRl, hOw, hAm, hUl]
  · rw [hExec]
    exact ((hStep.readU64 ⟨5, hi5⟩ vault 64 z5).trans hDeb).trans
      (congrArg (· - amount) ((S.facts 5 hi5).splAmount z5))
  · rw [hExec]
    exact ((hStep.readU64 ⟨3, hi3⟩ ownerTok 64 z3).trans hCred).trans
      (congrArg (· + amount) ((S.facts 3 hi3).splAmount z3))
  · intro k a hNeE hNeV hNeT hOld hLam
    rw [hExec]
    have hNotD : k ∉ metaKeys ms [⟨1, hi1⟩, ⟨3, hi3⟩, ⟨5, hi5⟩] := by
      change k ∉ [escrow, ownerTok, vault]
      simp [hNeE, hNeT, hNeV]
    have hView : (commitTx c ms sg u).acctOrEmpty k = c.acctOrEmpty k := hStep.view k hNotD
    have hOldE : c.acctOrEmpty k = a := by simp [Chain.acctOrEmpty, hOld]
    rw [hOldE] at hView
    cases hNew : (commitTx c ms sg u).accts k with
    | none =>
      unfold Chain.acctOrEmpty at hView
      rw [hNew] at hView
      have hZero : (0 : UInt64) = a.lamports := congrArg ChainAcct.lamports hView
      exact absurd hZero.symm hLam
    | some a' =>
      unfold Chain.acctOrEmpty at hView
      rw [hNew] at hView
      dsimp only at hView
      rw [hView]

theorem unlockVoteCoinsForward_proved : UnlockVoteCoinsForward := by
  intro c pid realm escrow owner ownerTok mint vault escAuth sg amount dec
    _ _ _ _ _ _
    S hOwnerSg hROwn hRSz hRMag hRMint hRVault
    hEOwn hESz hELam hEMag hERealm hEOwner hPos hLe hDue hVLam hTLam hSpl hPda hOff
  have R : UnlockReadyPartial pid realm owner mint vault escAuth
      (c.acctOrEmpty realm) (c.acctOrEmpty escrow) (c.acctOrEmpty vault)
      (c.acctOrEmpty mint) (c.acctOrEmpty ownerTok) amount dec
      (GovRealm.readBytes (c.acctOrEmpty realm).data).escAuthBump :=
    ⟨hROwn, hRSz, hRMag, rfl, hRMint, hRVault, hEOwn, hESz, hEMag, hERealm, hEOwner,
      hLe, hPos, hSpl, hPda, hOff⟩
  exact unlock_forward_ix S R hOwnerSg (unlockVoteIx_tag amount)
    (Nat.le_of_eq (unlockVoteIx_size amount).symm) (unlockVoteIx_amount amount)
    hDue hELam hVLam hTLam

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Governance.Proofs."

end Percolator.Governance.Proofs
