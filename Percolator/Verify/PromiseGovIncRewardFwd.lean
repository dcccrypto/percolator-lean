import LeanSVM.Verify.ExitViewAuto
/-
  `#200` G3 (`S13`): compiled forward exit of a staked governance voter, over an arbitrary chain and `LocalTxSetup`.
  The compiled opcodes are those of `Percolator.GovernanceModule.dispatch`, and the exit is Op 2 (`UnlockVoteCoins`).
    1. `unlockPrefix_runs`: the CPI-free prefix (all checks, clock gate, escrow debit) executes.
    2. `unlock_runs`: the handler executes, including the escrow-authority-signed classic SPL `TransferChecked`.
    3. `gov_unlock_step`: `dispatch` commits an `ExitStep` with the exact escrow, `ownerTok` and vault balances.
    4. `gov_staked_voter_exits_after_lock`: `advanceSlot → UnlockVoteCoins` as one `ExitTrace`.
  Incentive and reward claims are treated separately. Stake and vote are not composed here.
  The staked pre-state `UnlockReady` includes a vault balance covering the stake.
-/
import LeanSVM.Verify.SplExitAuto
import Percolator.GovernanceModule

namespace Percolator.Verify.PromiseGovIncRewardFwd
open LeanSVM.Verify.ExitViewAuto (Funded)

open LeanSVM LeanSVM.Verify MathSpecs TxCommitFrame FrameAuto WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.ConstructiveExitAuto
open Percolator.GovernanceModule LeanSVM.Verify.SplExitAuto

/-- Accounts of `UnlockVoteCoins` in handler order. Only the escrow record and the two token accounts are writable. -/
def unlockMetas (realm escrow owner ownerTok mint vault escAuth : Pubkey) : List TxAccMeta :=
  [⟨realm, false⟩, ⟨escrow, true⟩, ⟨owner, false⟩, ⟨ownerTok, true⟩, ⟨mint, false⟩, ⟨vault, true⟩,
    ⟨escAuth, false⟩, ⟨splTokenProgId, false⟩]

/-- Database facts of a voter whose escrow records `amount` staked coins: an initialized realm and escrow record
    of program `pid`, the realm's pinned mint and vault, the classic SPL facts of the transfer from the vault to
    the designated destination token account (`ownerTok`, not required to be owned by `owner`), and the escrow
    authority at the program address of `["govv", realm, bump]`. No fact mentions an admin. -/
structure UnlockReady (pid realm owner mint vault escAuth : Pubkey) (realmA escrowA vaultA mintA ownerTokA : ChainAcct)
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
  staked : byteArrayReadU64 escrowA.data 72 = amount
  positive : 0 < amount
  spl : SplTransferFacts vaultA mintA ownerTokA mint escAuth amount dec
  pda : pdaDerive (pda3SeedsBytes TAG_GOV_ESCROW realm bump) (pubkeyToBytes pid) = pubkeyToBytes escAuth
  offCurve : ConcreteIsOffCurvePda escAuth

variable {P : AgavePolicy} {c : Chain} {realm escrow owner ownerTok mint vault escAuth pid : Pubkey} {ix : ByteArray}
  {amount : UInt64} {dec bump : UInt8}

local notation "M" => unlockMetas realm escrow owner ownerTok mint vault escAuth
local macro "slot!" : term => `(by simp [unlockMetas])
local notation:max "Ready" c:max => UnlockReady pid realm owner mint vault escAuth (Chain.acctOrEmpty c realm)
  (Chain.acctOrEmpty c escrow) (Chain.acctOrEmpty c vault) (Chain.acctOrEmpty c mint) (Chain.acctOrEmpty c ownerTok)
local notation "ptr" S:max k:max => TxSlotBundle.slotPtr (LocalTxSetup.slots S) k
local notation "dat" S:max k:max => AccountView.dataPtr (TxSlotBundle.slotPtr (LocalTxSetup.slots S) k)

/-- The CPI-free prefix runs: every check passes once the lock slot is reached, the escrow record is debited to
    zero, and only memory and the stack pointer change. -/
theorem unlockPrefix_runs (S : LocalTxSetup c M [owner] ix pid) (R : Ready c amount dec bump)
    (len : 9 ≤ ix.size) (full : byteArrayReadU64 ix 1 = amount)
    (due : byteArrayReadU64 (c.acctOrEmpty escrow).data 80 ≤ c.slot) :
    TxForward.TxExecution (inSpan ((dat S 1) + VoteEscrow.amountOff) 8) (unlockPrefix ACC_MEM_LO) S.slots.sPre
      (fun r t => r = (ptr S 7, ptr S 5, ptr S 4, ptr S 3, ptr S 6, amount, dec, AccountView.keyPtr (ptr S 0), bump) ∧
        (∃ m sp, t = { S.slots.sPre with mem := m, stackSp := sp }) ∧ t.stackSp = S.slots.sPre.stackSp - 40 ∧
        t.readU64 ((dat S 1) + VoteEscrow.amountOff) = 0) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f7⟩ := And.intro (S.facts 0 slot!) (And.intro (S.facts 1 slot!) (And.intro
    (S.facts 2 slot!) (And.intro (S.facts 3 slot!) (And.intro (S.facts 4 slot!) (And.intro (S.facts 5 slot!)
    (S.facts 7 slot!))))))
  have z0 {n : Nat} (h : n ≤ 88) : n ≤ (c.acctOrEmpty realm).data.size := Nat.le_trans h (Nat.le_of_eq R.realmSize.symm)
  have z1 {n : Nat} (h : n ≤ 88) : n ≤ (c.acctOrEmpty escrow).data.size :=
    Nat.le_trans h (Nat.le_of_eq R.escrowSize.symm)
  have z3 {n : Nat} (h : n ≤ 165) : n ≤ (c.acctOrEmpty ownerTok).data.size :=
    Nat.le_trans h (Nat.le_of_eq R.spl.dstSize.symm)
  have hp := TxForward.fwd_parseIxOnly S.slots
  have len9 : (TxBuilderAuto.ixSlice S.slots).len ≥ 9 := UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ len)
  have g1 : (decide (UInt64.ofNat (M).length ≥ 8) && decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 9)) = true := by
    simpa using ⟨UInt64.le_refl 8, len9⟩
  have word : S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) = amount := (S.ixWord 1 len).trans full
  have nc (i : Nat) (hi : i < (M).length) : TxForward.TxExecState (fun _ => False)
      (AccountView.nextCursor (S.slots.slotPtr i)) S.slots.sPre (S.slots.slotPtr (i + 1)) S.slots.sPre :=
    TxForward.fwd_nextCursor S.slots hi
  obtain ⟨n0, n1, n2, n3, n4, n5, n6⟩ := And.intro (nc 0 slot!) (And.intro (nc 1 slot!) (And.intro (nc 2 slot!)
    (And.intro (nc 3 slot!) (And.intro (nc 4 slot!) (And.intro (nc 5 slot!) (nc 6 slot!))))))
  have nd (i : Nat) (hi : i < (M).length) : (S.slots.sPre.readU8 (S.slots.slotPtr i) == ABI.nonDupMarker) = true :=
    beq_iff_eq.mpr (S.facts i hi).marker
  obtain ⟨nd0, nd1, nd2, nd3, nd4, nd5, nd6, nd7⟩ := And.intro (nd 0 slot!) (And.intro (nd 1 slot!) (And.intro
    (nd 2 slot!) (And.intro (nd 3 slot!) (And.intro (nd 4 slot!) (And.intro (nd 5 slot!) (And.intro (nd 6 slot!)
    (nd 7 slot!)))))))
  clear nc nd
  simp only [Nat.reduceAdd] at n0 n1 n2 n3 n4 n5 n6
  have ow0 := decide_eq_true (f0.owned R.realmOwner)
  have ow1 := decide_eq_true (f1.owned R.escrowOwner)
  have dl0 : (S.slots.sPre.readU64 ((ptr S 0) + ABI.accDataLenOffset) == GovRealm.size) = true :=
    beq_iff_eq.mpr (f0.dataLen.trans (congrArg UInt64.ofNat R.realmSize))
  have dl1 : (S.slots.sPre.readU64 ((ptr S 1) + ABI.accDataLenOffset) == VoteEscrow.size) = true :=
    beq_iff_eq.mpr (f1.dataLen.trans (congrArg UInt64.ofNat R.escrowSize))
  have dl3 : (S.slots.sPre.readU64 ((ptr S 3) + ABI.accDataLenOffset) == 165) = true :=
    beq_iff_eq.mpr (f3.dataLen.trans (congrArg UInt64.ofNat R.spl.dstSize))
  have mg0 : (S.slots.sPre.readU32 ((dat S 0) + 0) == GOV_REALM_MAGIC) = true :=
    beq_iff_eq.mpr ((f0.readU32 0 (z0 (by decide))).trans R.realmMagic)
  have mg1 : (S.slots.sPre.readU32 ((dat S 1) + 0) == GOV_ESCROW_MAGIC) = true :=
    beq_iff_eq.mpr ((f1.readU32 0 (z1 (by decide))).trans R.escrowMagic)
  have sg2 : (S.slots.sPre.readU8 ((ptr S 2) + ABI.accIsSignerOffset) != 0) = true :=
    bne_iff_ne.mpr (f2.signer_ne (List.mem_singleton_self _))
  have wr1 : (S.slots.sPre.readU8 ((ptr S 1) + ABI.accIsWritableOffset) != 0) = true :=
    bne_iff_ne.mpr (f1.writable_ne (S.metaWritable ⟨1, slot!⟩ rfl))
  have tk7 : readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 7)) =
      { w0 := CPI.TOKEN_PROG_W0, w1 := CPI.TOKEN_PROG_W1, w2 := CPI.TOKEN_PROG_W2, w3 := CPI.TOKEN_PROG_W3 } := f7.key
  have ke1 : readPubkey S.slots.sPre ((dat S 1) + VoteEscrow.realmOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 0)) :=
    ((f1.readPubkey 8 (z1 (by decide))).trans R.escrowRealm).trans f0.key.symm
  have ke2 : readPubkey S.slots.sPre ((dat S 1) + VoteEscrow.ownerOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 2)) :=
    ((f1.readPubkey 40 (z1 (by decide))).trans R.escrowVoter).trans f2.key.symm
  have ke3 : readPubkey S.slots.sPre ((dat S 0) + GovRealm.mintOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 4)) :=
    ((f0.readPubkey 8 (z0 (by decide))).trans R.realmMint).trans f4.key.symm
  have ke4 : readPubkey S.slots.sPre ((dat S 0) + GovRealm.escrowVaultOff) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 5)) :=
    ((f0.readPubkey 56 (z0 (by decide))).trans R.realmVault).trans f5.key.symm
  have kn : (!decide (readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 5)) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 3)))) = true :=
    (Bool.not_eq_true' _).mpr (decide_eq_false fun h => S.key_ne (i := ⟨5, slot!⟩) (j := ⟨3, slot!⟩)
      (Fin.ne_of_val_ne (Nat.succ_ne_succ_iff.mpr (by decide)))
      ((f5.key.symm.trans h).trans f3.key))
  have ow3 : decide (readPubkey S.slots.sPre (AccountView.ownerPtr (ptr S 3)) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 7))) = true :=
    decide_eq_true ((f3.owner.trans R.spl.dstOwner).trans f7.key.symm)
  have mt3 : decide (readPubkey S.slots.sPre (dat S 3) =
      readPubkey S.slots.sPre (AccountView.keyPtr (ptr S 4))) = true :=
    decide_eq_true (((u64_add_0 _ ▸ f3.readPubkey 0 (z3 (by decide))).trans R.spl.dstMint).trans f4.key.symm)
  have in3 : (S.slots.sPre.readU8 ((dat S 3) + 108) == 1) = true :=
    beq_iff_eq.mpr ((f3.readU8 108 (z3 (by decide))).trans R.spl.dstInit)
  have am : decide (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1) > 0) = true :=
    decide_eq_true (word.symm ▸ R.positive)
  have lk : decide (S.slots.sPre.slot ≥ S.slots.sPre.readU64 ((dat S 1) + VoteEscrow.unlockSlotOff)) = true :=
    decide_eq_true ((f1.readU64 80 (z1 (by decide))).symm ▸ due)
  have held : S.slots.sPre.readU64 ((dat S 1) + VoteEscrow.amountOff) = amount :=
    (f1.readU64 72 (z1 (by decide))).trans R.staked
  have sb : (S.slots.sPre.readU64 ((TxBuilderAuto.ixSlice S.slots).ptr + 1)).toNat ≤
      (S.slots.sPre.readU64 ((dat S 1) + VoteEscrow.amountOff)).toNat :=
    Nat.le_of_eq (congrArg _ (word.trans held.symm))
  have g := f1.field (off := 72) (w := 8) (z1 (by decide))
  have dc : S.slots.sPre.readU8 ((dat S 4) + 44) = dec :=
    (f4.readU8 44 (Nat.le_trans (by decide) (Nat.le_of_eq R.spl.mintSize.symm))).trans R.spl.mintDecimals
  have bp : S.slots.sPre.readU8 ((dat S 0) + GovRealm.escAuthBumpOff) = bump :=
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
  exact ⟨rfl, ⟨_, _, rfl⟩, rfl, (SvmState.readU64_writeU64_same _ _ _).trans (UInt64.sub_self _)⟩

local notation "D3" => ([⟨1, slot!⟩, ⟨3, slot!⟩, ⟨5, slot!⟩] : List (Fin (List.length M)))

/-- The whole handler runs: after the prefix, the escrow authority signs the `TransferChecked` of `amount` from the
    vault to the designated destination token account (`ownerTok`). -/
theorem unlock_runs (S : LocalTxSetup c M [owner] ix pid) (R : Ready c amount dec bump)
    (len : 9 ≤ ix.size) (full : byteArrayReadU64 ix 1 = amount)
    (due : byteArrayReadU64 (c.acctOrEmpty escrow).data 80 ≤ c.slot) :
    TxForward.TxExecution (dirtyData S.slots D3) (handleUnlockVoteCoins ACC_MEM_LO) S.slots.sPre (fun _ u =>
      u.readU64 ((dat S 1) + 72) = 0 ∧ splBalance u (ptr S 3) = splBalance S.slots.sPre (ptr S 3) + amount ∧
      splBalance u (ptr S 5) = splBalance S.slots.sPre (ptr S 5) - amount) := by
  obtain ⟨_, t, e₁, rfl, ⟨m, sp₀, plain⟩, sp, zero⟩ := unlockPrefix_runs S R len full due
  have f1 := S.facts 1 slot!
  have z1 : 72 + 8 ≤ (S.slots.acct ⟨1, slot!⟩).data.size := Nat.le_trans (by decide) (Nat.le_of_eq R.escrowSize.symm)
  have s5 : (S.slots.acct ⟨5, slot!⟩).data.size = 165 := R.spl.srcSize
  have s3 : (S.slots.acct ⟨3, slot!⟩).data.size = 165 := R.spl.dstSize
  have s4 : (S.slots.acct ⟨4, slot!⟩).data.size = 82 := R.spl.mintSize
  have own (x : Ptr) (hx : inSpan ((dat S 1) + VoteEscrow.amountOff) 8 x) {d : List (Fin (List.length M))}
      (hd : ⟨1, slot!⟩ ∈ d) : dirtyData S.slots d x :=
    WireAuto.in_dirtyData_padded (b := S.slots) (i := ⟨1, slot!⟩) hd rfl (off := 72) (w := 8)
      (Nat.le_trans z1 (Nat.le_add_right _ _)) hx
  have frame : MemStackOr S.slots.sPre t (dirtyData S.slots [⟨1, slot!⟩]) :=
    e₁.mem.weaken fun x hx => own x hx (List.mem_singleton_self _)
  have I := (S.transferInputs (tok := ⟨7, slot!⟩) (src := ⟨5, slot!⟩) (mint := ⟨4, slot!⟩) (dst := ⟨3, slot!⟩)
    (auth := ⟨6, slot!⟩) (by simp) (S.metaWritable ⟨5, slot!⟩ rfl) (S.metaWritable ⟨3, slot!⟩ rfl) rfl rfl rfl
    R.spl).toGeneral
    (S.slotSpanDisjoint (i := ⟨5, slot!⟩) (j := ⟨4, slot!⟩) (by simp) (by simp [slotSize, s5]) (by simp [slotSize, s4]))
    (S.slotSpanDisjoint (i := ⟨3, slot!⟩) (j := ⟨4, slot!⟩) (by simp) (by simp [slotSize, s3]) (by simp [slotSize, s4]))
  have J := transferInputs_after S I R.spl.srcNonExec R.spl.dstNonExec plain frame (by simp)
  have room : StackRoom t 449 := by
    rw [StackRoom, sp, show S.slots.sPre.stackSp = STACK_MEM_HI from rfl]
    decide
  have seed : readPubkey t (AccountView.keyPtr (ptr S 0)) = realm := key_after S frame (i := ⟨0, slot!⟩) (by simp)
  have auth : accKey t (ptr S 6) = escAuth := key_after S frame (i := ⟨6, slot!⟩) (by simp)
  have caller : t.callerProgramId = pubkeyToBytes pid := congrArg SvmState.callerProgramId plain
  obtain ⟨⟨⟩, u, e₂, debit, credit⟩ := tokenTransferCheckedSigned_succeeds_general (tag := TAG_GOV_ESCROW)
    (bump := bump) J room (inAccMem_iff_spanValid.mpr (S.facts 0 slot!).keySpan)
    (caller ▸ (rfl : (pubkeyToBytes pid).length = 32))
    (by rw [seed, caller, auth]
        exact R.pda) (auth.symm ▸ R.offCurve)
  have fld := f1.field (off := 72) (w := 8) z1
  have w64 : (64 : UInt64).toNat + (8 : UInt64).toNat = 72 := rfl
  have d5 : spansDisjoint ((dat S 1) + 72) 8 ((dat S 5) + 64) 8 :=
    S.dataDisjoint (i := ⟨1, slot!⟩) (j := ⟨5, slot!⟩) (by simp) (Nat.le_trans z1 (Nat.le_add_right _ _)) (by omega)
  have d3 : spansDisjoint ((dat S 1) + 72) 8 ((dat S 3) + 64) 8 :=
    S.dataDisjoint (i := ⟨1, slot!⟩) (j := ⟨3, slot!⟩) (by simp) (Nat.le_trans z1 (Nat.le_add_right _ _)) (by omega)
  refine ⟨(), u, (TxForward.fwd_bind e₁ e₂).weaken fun x hx => hx.elim (own x · (by simp))
    (S.transferWrites_dirty (src := ⟨5, slot!⟩) (dst := ⟨3, slot!⟩) (by simp) (by simp) (by omega) (by omega) x), ?_,
    credit.trans (congrArg (· + amount) (readU64_after S frame (i := ⟨3, slot!⟩) (by simp) (by decide))),
    debit.trans (congrArg (· - amount) (readU64_after S frame (i := ⟨5, slot!⟩) (by simp) (by decide)))⟩
  refine (readU64_outside_writes e₂.mem ⟨fld.2.2, Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_eq fld.1) 8) ?_⟩
    fun x hx hw => ?_).trans zero
  · have := (f1.spanValid (w := 88) (Nat.le_of_eq R.escrowSize.symm)).2
    have : (88 : UInt64).toNat = 88 := rfl
    have : (72 : UInt64).toNat = 72 := rfl
    omega
  · replace hw : inSpan ((dat S 5) + 64) 8 x ∨ inSpan ((dat S 3) + 64) 8 x := hw
    unfold spansDisjoint at d5 d3
    unfold inSpan at hx hw
    omega

/-- **Compiled `UnlockVoteCoins` commits (`S13`).** For every chain and serialized transaction signed by the owner
    alone, `Governance.dispatch` with `[2, amount]` succeeds once the lock slot is reached and commits: the escrow
    record holds zero, the vault lost exactly the staked `amount`, and the transfer credits the designated
    destination token account (`ownerTok`) with it. Nothing here proves `ownerTok` is owned by `owner`. -/
theorem gov_unlock_step (S : LocalTxSetup c M [owner] ix pid) (signed : P.Signed [owner]) (R : Ready c amount dec bump)
    (funded : Funded c M)
    (tag : byteArrayRead ix 0 = 2) (len : 9 ≤ ix.size) (full : byteArrayReadU64 ix 1 = amount)
    (due : byteArrayReadU64 (c.acctOrEmpty escrow).data 80 ≤ c.slot) :
    ∃ t, ExitStep P pid dispatch S D3 t ∧
      byteArrayReadU64 ((commitTx c M [owner] t).acctOrEmpty escrow).data 72 = 0 ∧
      ((commitTx c M [owner] t).acctOrEmpty ownerTok).splAmount = (c.acctOrEmpty ownerTok).splAmount + amount ∧
      ((commitTx c M [owner] t).acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - amount := by
  have z3 : 72 ≤ (S.slots.acct ⟨3, slot!⟩).data.size := Nat.le_trans (by decide) (Nat.le_of_eq R.spl.dstSize.symm)
  have z5 : 72 ≤ (S.slots.acct ⟨5, slot!⟩).data.size := Nat.le_trans (by decide) (Nat.le_of_eq R.spl.srcSize.symm)
  obtain ⟨t, p, zero, credit, debit⟩ : ∃ t, ExitStep P pid dispatch S D3 t ∧ t.readU64 ((dat S 1) + 72) = 0 ∧
      splBalance t (ptr S 3) = splBalance S.slots.sPre (ptr S 3) + amount ∧
      splBalance t (ptr S 5) = splBalance S.slots.sPre (ptr S 5) - amount := by
    refine exists_exit_step_of_txExecution S signed (W := dirtyData S.slots D3) ?_ (fun _ h => h)
      (by svm_slots_writable) funded
    have run := unlock_runs S R len full due
    have hp := TxForward.fwd_parseIxOnly S.slots
    have g0 : decide ((TxBuilderAuto.ixSlice S.slots).len ≥ 1) = true :=
      decide_eq_true (UInt64.le_iff_toNat_le.mpr (S.ixLen ▸ Nat.le_trans (by decide) len))
    have pos : 0 < ix.size := Nat.lt_of_lt_of_le (by decide) len
    have op0 := S.ixTag_ne 0 pos tag (w := 0) (by decide)
    have op1 := S.ixTag_ne 0 pos tag (w := 1) (by decide)
    have op2 := S.ixTag 0 pos tag
    unfold dispatch
    svm_chain_fwd S using [hp, run]
  exact ⟨t, p, (p.readU64 ⟨1, slot!⟩ escrow 72 (Nat.le_trans (by decide) (Nat.le_of_eq R.escrowSize.symm))).trans zero,
    ((p.readU64 ⟨3, slot!⟩ ownerTok 64 z3).trans credit).trans (congrArg (· + amount) ((S.facts 3 slot!).splAmount z3)),
    ((p.readU64 ⟨5, slot!⟩ vault 64 z5).trans debit).trans (congrArg (· - amount) ((S.facts 5 slot!).splAmount z5))⟩

/-- **Staked voter exits after the lock (`S13`).** From any chain where the escrow records `amount` staked coins
    with lock slot `unlock`, waiting to any slot `now ≥ unlock` and sending one owner-signed `UnlockVoteCoins` is an
    exit trace of the compiled program that credits the designated destination token account (`ownerTok`) with
    100% of the stake. No other key signs and no other account of the database changes. -/
theorem gov_staked_voter_exits_after_lock (S : LocalTxSetup c M [owner] ix pid) (signed : P.Signed [owner])
    (funded : Funded c M)
    (R : Ready c amount dec bump) (tag : byteArrayRead ix 0 = 2) (len : 9 ≤ ix.size)
    (full : byteArrayReadU64 ix 1 = amount) {now : UInt64} (later : c.slot.toNat ≤ now.toNat)
    (due : byteArrayReadU64 (c.acctOrEmpty escrow).data 80 ≤ now) :
    ∃ c', ExitTrace P pid dispatch (metaKeys M D3) ((M).map TxAccMeta.key) c c' ∧ c'.slot = now ∧
      byteArrayReadU64 (c'.acctOrEmpty escrow).data 72 = 0 ∧
      (c'.acctOrEmpty ownerTok).splAmount = (c.acctOrEmpty ownerTok).splAmount + amount ∧
      (c'.acctOrEmpty vault).splAmount = (c.acctOrEmpty vault).splAmount - amount ∧
      ∀ k ∉ [escrow, ownerTok, vault], c'.acctOrEmpty k = c.acctOrEmpty k := by
  obtain ⟨t, p, q⟩ := gov_unlock_step (P := P) (setup_tick S now) signed R funded tag len full due
  have tr : ExitTrace P pid dispatch (metaKeys M D3) ((M).map TxAccMeta.key) c _ :=
    (ExitTrace.refl.wait later).trans (.step p)
  exact ⟨_, tr, rfl, q.1, q.2.1, q.2.2, tr.untouched⟩

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM
  (LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseGovIncRewardFwd.")

end Percolator.Verify.PromiseGovIncRewardFwd
