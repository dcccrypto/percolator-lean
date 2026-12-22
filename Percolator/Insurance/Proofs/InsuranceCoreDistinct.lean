/-
  Percolator.Insurance.Proofs.InsuranceCoreDistinct
  Program-owned account typing genesis (`InsOwnedTypedGenesis`):
  1. Empty-pid genesis satisfies `InsOwnedTyped c pid`.
  2. `InsOwnedTyped c pid` implies `CoreDistinctFromPid c pid`.
  3. All `InsuranceModule` ops `0..5` and unknown `≥ 6` preserve `InsOwnedTyped`, deriving
     `pool.core ≠ pid` on `Op 0 InitPool` from `MAGIC_MARKET ∉ {MAGIC_INS_POOL, MAGIC_INS_RECPT}`.
-/
import Percolator.Insurance.Proofs.InsuranceLedgerKit

set_option autoImplicit false
namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit
open Percolator.Verify.PromiseInsBufDelayedExitFwd

private theorem words_apply_data_size (k : Pubkey) (ws : List (UInt64 × UInt64))
    (db : Pubkey → ChainAcct) :
    ((Contract.words k ws).apply db k).data.size = (db k).data.size := by
  induction ws generalizing db with
  | nil => rfl
  | cons w ws ih =>
    simp only [Contract.words, Contract.apply]
    rw [ih]
    simp [patch_size]

private theorem magic_mkt_ne_pool : MAGIC_MARKET ≠ MAGIC_INS_POOL := by decide
private theorem magic_mkt_ne_recpt : MAGIC_MARKET ≠ MAGIC_INS_RECPT := by decide
private theorem magic_mkt_ne_zero : MAGIC_MARKET ≠ 0 := by decide
private theorem magic_pool_ne_zero : MAGIC_INS_POOL ≠ 0 := by decide

private theorem insOwnedTyped_of_data_eq {a b : ChainAcct} {pid : Pubkey}
    (hData : b.data = a.data)
    (h : (InsPoolOff.size.toNat ≤ a.data.size ∧ (InsPoolView.readBytes a.data).magic = MAGIC_INS_POOL ∧
        (InsPoolView.readBytes a.data).core ≠ pid) ∨
      (a.data.size = InsRecOff.size.toNat ∧
        ((InsReceiptView.readBytes a.data).magic = 0 ∨ (InsReceiptView.readBytes a.data).magic = MAGIC_INS_RECPT))) :
    (InsPoolOff.size.toNat ≤ b.data.size ∧ (InsPoolView.readBytes b.data).magic = MAGIC_INS_POOL ∧
      (InsPoolView.readBytes b.data).core ≠ pid) ∨
    (b.data.size = InsRecOff.size.toNat ∧
      ((InsReceiptView.readBytes b.data).magic = 0 ∨ (InsReceiptView.readBytes b.data).magic = MAGIC_INS_RECPT)) := by
  rw [hData]
  exact h

private theorem runInsCpi_readOnly_eq {c : Chain} {pid : Pubkey} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {k : Pubkey}
    (hRO : metaIsWritable ms k = false) :
    (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
  unfold runInsCpi executeChainTxnWithCpi
  dsimp only
  cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
  | err _ _ => rfl
  | ok _ sP => exact commitTx_readOnly_eq c ms sg sP hRO

/-- Inductive genesis + all-op preservation of `InsOwnedTyped` (and hence `CoreDistinctFromPid`). -/
theorem ins_owned_typed_genesis : InsOwnedTypedGenesis := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Empty-pid genesis
    intro c pid hEmpty k a hLk hOwn
    exact absurd hOwn (hEmpty k a hLk)
  · -- Part 2: `InsOwnedTyped → CoreDistinctFromPid`
    intro c pid hTyped k a hLk hOwn _ hMag
    rcases hTyped k a hLk hOwn with ⟨_, _, hCoreNe⟩ | ⟨_, hZ | hR⟩
    · exact hCoreNe
    · exact absurd (hMag.symm.trans hZ) magic_pool_ne_zero
    · exact absurd (hMag.symm.trans hR) magic_pool_ne_recpt
  · -- Part 3: Preservation across ALL ops `0..5` + unknown `≥ 6`
    intro c pid ms sg ix cpi S hLive hPidNz hCpiNF hOp0Cpi hTyped
    have hCoreDist : CoreDistinctFromPid c pid := fun k a hLk hOwn _ hMag => by
      rcases hTyped k a hLk hOwn with ⟨_, _, hCoreNe⟩ | ⟨_, hZ | hR⟩
      · exact hCoreNe
      · exact absurd (hMag.symm.trans hZ) magic_pool_ne_zero
      · exact absurd (hMag.symm.trans hR) magic_pool_ne_recpt
    by_cases hOk : insCpiOk c pid ms sg ix cpi = true
    · have hIxPos : 0 < ix.size := Classical.byContradiction fun h0 => by
        have hEq0 : ix.size = 0 := Nat.eq_zero_of_not_pos h0
        have hRej := (dispatch_rejects_unknown_opcode c pid ms sg ix cpi S (Or.inl hEq0)).1
        rw [hRej] at hOk
        cases hOk
      have hOpLt6 : (byteArrayRead ix 0).toNat < 6 := Classical.byContradiction fun hGe => by
        have hGe6 : 6 ≤ byteArrayRead ix 0 := UInt8.le_iff_toNat_le.mpr (by
          have : (6 : UInt8).toNat = 6 := rfl
          omega)
        have hRej := (dispatch_rejects_unknown_opcode c pid ms sg ix cpi S (Or.inr hGe6)).1
        rw [hRej] at hOk
        cases hOk
      let op := byteArrayRead ix 0
      have hOpCases : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by
        have hN : op.toNat < 6 := hOpLt6
        have hC : op.toNat = 0 ∨ op.toNat = 1 ∨ op.toNat = 2 ∨
            op.toNat = 3 ∨ op.toNat = 4 ∨ op.toNat = 5 := by omega
        rcases hC with h | h | h | h | h | h
        · exact Or.inl (UInt8.toNat_inj.mp h)
        · exact Or.inr (Or.inl (UInt8.toNat_inj.mp h))
        · exact Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.mp h)))))
      rcases hOpCases with hOp0 | hOp1 | hOp2 | hOp3 | hOp4 | hOp5
      · -- Op 0 (`InitPool`): `cpi = defaultCpiHandler`, `percProg.key ≠ pid` from `MAGIC_MARKET`
        have hCpiDef := hOp0Cpi hIxPos hOp0
        subst hCpiDef
        have hOk0 : insOk c pid ms sg ix = true := hOk
        obtain ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, rest, p', hMsEq,
          _, _, _, _, _, _, _, _, _, _, hMktOwn, _, hMktMag, _, _, _, _, _, _, _,
          hP'Lk, _, hP'Sz, _, hP'Rd, hFrame⟩ :=
          initPoolCreatesBoundPool_proved c pid ms sg ix S hLive hIxPos hOp0 hOk0
        obtain ⟨pool2, payer2, rest2, hMs2, _, hPayerPost, hPayerNonPid⟩ :=
          op0_payer_frame S hLive hPidNz hIxPos hOp0 hOk0
        rw [hMsEq] at hMs2
        obtain ⟨rfl, hRest2⟩ := List.cons.inj hMs2
        obtain ⟨rfl, _⟩ := List.cons.inj hRest2
        have hCoreNePid : percProg.key ≠ pid := by
          intro hEq
          rw [hEq] at hMktOwn
          obtain ⟨m0a, hM0Lk, hM0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hMktOwn
          rw [hM0Eq] at hMktOwn hMktMag
          rcases hTyped mkt.key m0a hM0Lk hMktOwn with ⟨_, hPMag, _⟩ | ⟨_, hZ | hR⟩
          · exact magic_mkt_ne_pool (hMktMag.symm.trans hPMag)
          · exact magic_mkt_ne_zero (hMktMag.symm.trans hZ)
          · exact magic_mkt_ne_recpt (hMktMag.symm.trans hR)
        intro k a' hLk' hOwn'
        by_cases hk0 : k = pool.key
        · subst hk0
          change (runIns c pid ms sg ix).accts pool.key = some a' at hLk'
          rw [hP'Lk] at hLk'
          obtain rfl := Option.some.inj hLk'
          left
          refine ⟨Nat.le_of_eq hP'Sz.symm, ?_, ?_⟩
          · rw [hP'Rd]
          · rw [hP'Rd]
            exact hCoreNePid
        · by_cases hk1 : k = payer.key
          · subst hk1
            change (runIns c pid ms sg ix).accts payer.key = some a' at hLk'
            by_cases hPrePid : ∃ a, c.accts payer.key = some a ∧ a.owner = pid
            · obtain ⟨a, hLk, hOwn⟩ := hPrePid
              obtain ⟨_, hDat''⟩ := hPayerPost a a' hLk hLk'
              exact insOwnedTyped_of_data_eq hDat'' (hTyped payer.key a hLk hOwn)
            · have hPreNP : ∀ a, c.accts payer.key = some a → a.owner ≠ pid := by
                intro a hLk hOwn
                exact hPrePid ⟨a, hLk, hOwn⟩
              exact absurd hOwn' (hPayerNonPid hPreNP a' hLk')
          · change (runIns c pid ms sg ix).accts k = some a' at hLk'
            rw [hFrame k hk0 hk1] at hLk'
            exact hTyped k a' hLk' hOwn'
      · -- Op 1 (`Deposit`)
        obtain ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, _, _,
          p', r', hMsEq, _, _, _, ⟨hPoolOwn, hPoolSz, hPoolMag, hPoolCore, _, _, _⟩,
          _, _, _, _, _, _, _, _, _, _, _, _, _, hP'Lk, hR'Lk, _, _⟩ :=
          deposit_zero_dilution_and_books c pid ms sg ix cpi S hLive hIxPos hOp1 hOk
        obtain ⟨pool2, receipt2, owner2, dex2, mkt2, srcTok2, mint2, vault2, tok2, core2, rest2,
          p'2, r'2, hMs2, hP'Lk2, hR'Lk2, _, hP'Sz, hP'Mag, hP'Core, _, hR'Sz, hR'Mag, _, _,
          hOtherFr⟩ :=
          op1_slot_frame S hLive hPidNz hIxPos hOp1 hOk
        have hMsEq2 := hMsEq.symm.trans hMs2
        simp only [List.cons.injEq] at hMsEq2
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMsEq2
        rw [hP'Lk] at hP'Lk2
        obtain rfl := Option.some.inj hP'Lk2
        rw [hR'Lk] at hR'Lk2
        obtain rfl := Option.some.inj hR'Lk2
        have hCoreNePid : core.key ≠ pid := by
          obtain ⟨p0a, hP0Lk, hP0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hPoolOwn
          rw [hP0Eq] at hPoolOwn hPoolSz hPoolMag hPoolCore
          rw [← hPoolCore]
          exact hCoreDist pool.key p0a hP0Lk hPoolOwn hPoolSz hPoolMag
        have hNF1 : CpiNoForgePid pid cpi := hCpiNF hIxPos (by
          change op ≠ 0
          rw [hOp1]
          decide)
        intro k a' hLk' hOwn'
        by_cases hk0 : k = pool.key
        · subst hk0
          rw [hP'Lk] at hLk'
          obtain rfl := Option.some.inj hLk'
          left
          exact ⟨hP'Sz ▸ hPoolSz, hP'Mag, hP'Core ▸ hCoreNePid⟩
        · by_cases hk1 : k = receipt.key
          · subst hk1
            rw [hR'Lk] at hLk'
            obtain rfl := Option.some.inj hLk'
            exact Or.inr ⟨hR'Sz, Or.inr hR'Mag⟩
          · obtain ⟨hLiveFr, hNF⟩ := hOtherFr hCoreNePid.symm k hk0 hk1
            by_cases hPrePid : ∃ a, c.accts k = some a ∧ a.owner = pid
            · obtain ⟨a, hLk, hOwn⟩ := hPrePid
              by_cases hWr : metaIsWritable ms k = true
              · have hLam := hLive k hWr a hLk
                obtain ⟨a'', hLk'', _, hDat''⟩ := hLiveFr a hLk hOwn hLam
                rw [hLk'] at hLk''
                obtain rfl := Option.some.inj hLk''
                exact insOwnedTyped_of_data_eq hDat'' (hTyped k a hLk hOwn)
              · have hRO : metaIsWritable ms k = false := Bool.eq_false_iff.mpr hWr
                rw [runInsCpi_readOnly_eq hRO] at hLk'
                exact hTyped k a' hLk' hOwn'
            · have hPreNP : ∀ a, c.accts k = some a → a.owner ≠ pid := by
                intro a hLk hOwn
                exact hPrePid ⟨a, hLk, hOwn⟩
              exact absurd hOwn' (hNF hNF1 hPreNP a' hLk')
      · -- Op 2 (`Withdraw`)
        obtain ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, p', r',
          hMsEq, _, _, ⟨hPoolOwn, hPoolSz, hPoolMag, hPoolCore, _, _, _⟩, ⟨_, _, hRecMag, _, _⟩,
          _, _, _, _, _, _, _, _, _, _, hP'Lk, hR'Lk, hP'Rd, hR'Rd, _⟩ :=
          withdraw_cash_only_and_bounds c pid ms sg ix cpi S hLive hIxPos hOp2 hOk
        obtain ⟨pool2, receipt2, owner2, dex2, mkt2, dest2, mint2, vault2, tok2, core2, rest2,
          p'2, r'2, hMs2, hP'Lk2, hR'Lk2, hOp2Fr⟩ :=
          op2_slot_frame S hLive hPidNz hIxPos hOp2 hOk
        have hMsEq2 := hMsEq.symm.trans hMs2
        simp only [List.cons.injEq] at hMsEq2
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMsEq2
        rw [hP'Lk] at hP'Lk2
        obtain rfl := Option.some.inj hP'Lk2
        rw [hR'Lk] at hR'Lk2
        obtain rfl := Option.some.inj hR'Lk2
        have hCoreNePid : core.key ≠ pid := by
          obtain ⟨p0a, hP0Lk, hP0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hPoolOwn
          rw [hP0Eq] at hPoolOwn hPoolSz hPoolMag hPoolCore
          rw [← hPoolCore]
          exact hCoreDist pool.key p0a hP0Lk hPoolOwn hPoolSz hPoolMag
        obtain ⟨_, hP'Sz, _, hR'Sz, hOtherFr⟩ := hOp2Fr hCoreNePid.symm
        have hNF2 : CpiNoForgePid pid cpi := hCpiNF hIxPos (by
          change op ≠ 0
          rw [hOp2]
          decide)
        intro k a' hLk' hOwn'
        by_cases hk0 : k = pool.key
        · subst hk0
          rw [hP'Lk] at hLk'
          obtain rfl := Option.some.inj hLk'
          left
          refine ⟨hP'Sz ▸ hPoolSz, ?_, ?_⟩
          · rw [hP'Rd]
            exact hPoolMag
          · rw [hP'Rd]
            exact hPoolCore ▸ hCoreNePid
        · by_cases hk1 : k = receipt.key
          · subst hk1
            rw [hR'Lk] at hLk'
            obtain rfl := Option.some.inj hLk'
            right
            refine ⟨hR'Sz, Or.inr ?_⟩
            rw [hR'Rd]
            exact hRecMag
          · obtain ⟨hLiveFr, hNF⟩ := hOtherFr k hk0 hk1
            by_cases hPrePid : ∃ a, c.accts k = some a ∧ a.owner = pid
            · obtain ⟨a, hLk, hOwn⟩ := hPrePid
              by_cases hWr : metaIsWritable ms k = true
              · have hLam := hLive k hWr a hLk
                obtain ⟨a'', hLk'', _, hDat''⟩ := hLiveFr a hLk hOwn hLam
                rw [hLk'] at hLk''
                obtain rfl := Option.some.inj hLk''
                exact insOwnedTyped_of_data_eq hDat'' (hTyped k a hLk hOwn)
              · have hRO : metaIsWritable ms k = false := Bool.eq_false_iff.mpr hWr
                rw [runInsCpi_readOnly_eq hRO] at hLk'
                exact hTyped k a' hLk' hOwn'
            · have hPreNP : ∀ a, c.accts k = some a → a.owner ≠ pid := by
                intro a hLk hOwn
                exact hPrePid ⟨a, hLk, hOwn⟩
              exact absurd hOwn' (hNF hNF2 hPreNP a' hLk')
      · -- Op 3 (`CloseReceipt`): CPI-agnostic
        obtain ⟨hOkEq, hRunEq⟩ := ops345_cpi_agnostic (cpi := cpi) S hIxPos (Or.inl hOp3)
        have hOk3 : insOk c pid ms sg ix = true := hOkEq.symm.trans hOk
        obtain ⟨recM, ownM, rest, hMs3, _, _, hRecOwn3, _, _, _, _, hReap, hCredit, hFrame⟩ :=
          closeReceiptReapsEmptyAndRefundsRent_proved.2 c pid ms sg ix S hLive hIxPos hOp3 hOk3
        obtain ⟨hNoWrap, hWrMeta0⟩ := op3_lamports_no_wrap S hIxPos hOp3 hOk3 hMs3
        obtain ⟨r0a, hR0Lk, hR0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hRecOwn3
        have hR0LamNz : r0a.lamports ≠ 0 := hLive recM.key hWrMeta0 r0a hR0Lk
        have hSumNz : (c.acctOrEmpty ownM.key).lamports + (c.acctOrEmpty recM.key).lamports ≠ 0 := by
          intro hZ
          have hN := u64_add_toNat_noWrap hNoWrap
          rw [hZ, UInt64.toNat_zero, hR0Eq] at hN
          have : r0a.lamports.toNat = 0 := by omega
          exact hR0LamNz (UInt64.toNat_inj.mp this)
        have hOwnPost := hCredit hSumNz
        intro k a' hLk' hOwn'
        rw [hRunEq] at hLk'
        by_cases hk0 : k = recM.key
        · subst hk0
          rw [hReap] at hLk'
          cases hLk'
        · by_cases hk1 : k = ownM.key
          · subst hk1
            rw [hOwnPost] at hLk'
            obtain rfl := Option.some.inj hLk'
            obtain ⟨o0a, hO0Lk, hO0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hOwn'
            rw [hO0Eq] at hOwn'
            exact insOwnedTyped_of_data_eq (by rw [hO0Eq]) (hTyped ownM.key o0a hO0Lk hOwn')
          · rw [hFrame k hk0 hk1] at hLk'
            exact hTyped k a' hLk' hOwn'
      · -- Op 4 (`RequestWithdraw`): CPI-agnostic
        obtain ⟨hOkEq, hRunEq⟩ := ops345_cpi_agnostic (cpi := cpi) S hIxPos (Or.inr (Or.inl hOp4))
        have hOk4 : insOk c pid ms sg ix = true := hOkEq.symm.trans hOk
        obtain ⟨poolM, recM, ownM, mktM, rest, r', hMs4, _, _, _, _, _, _, _, _,
          _, hRecSz4, hRMag4, _, _, _, _, _, _, hR'Lk, hR'Rd, _, hFrame⟩ :=
          requestWithdrawLocksQueueAndExitCap_proved.2 c pid ms sg ix S hLive hIxPos hOp4 hOk4
        have hR'Sz : r'.data.size = InsRecOff.size.toNat := by
          let q : QueueShape := ⟨recM.isWritable, ownM.isWritable, rest, poolM.isWritable, mktM.isWritable⟩
          have hMsQ : ms = requestMetas poolM.key recM.key ownM.key mktM.key q := hMs4
          rw [hMsQ] at S hOk4 hR'Lk
          have hP := StrictInput.Prefix.ofLocal 4 S
          have hOut := request_refines (q := q) hP hOp4
          have hAccts : (runIns c pid (requestMetas poolM.key recM.key ownM.key mktM.key q) sg ix).accts =
              (requestContract c pid poolM.key recM.key ownM.key mktM.key sg ix q).commit
                ⟨pid, requestMetas poolM.key recM.key ownM.key mktM.key q, sg⟩ c := by
            rw [hOut.2, show Contract.succeeded (dispatch ACC_MEM_LO hP.slots.sPre) = true from hOk4]
            rfl
          rw [hAccts] at hR'Lk
          unfold Contract.commit at hR'Lk
          dsimp only at hR'Lk
          split at hR'Lk
          · split at hR'Lk
            · cases hR'Lk
            · obtain rfl := Option.some.inj hR'Lk
              unfold requestContract Query.Update.model at *
              cases hEv : (requestAction (poolOf c poolM.key).kind).eval
                  (requestInput c pid poolM.key recM.key ownM.key mktM.key sg ix q) c.slot with
              | error _ =>
                simp only [Query.Update.contract, Contract.apply]
                exact hRecSz4
              | ok fs =>
                simp only [Query.Update.contract]
                exact (words_apply_data_size recM.key fs c.acctOrEmpty).trans hRecSz4
          · rw [← hRecSz4]
            unfold Chain.acctOrEmpty
            rw [hR'Lk]
        intro k a' hLk' hOwn'
        rw [hRunEq] at hLk'
        by_cases hk1 : k = recM.key
        · subst hk1
          rw [hR'Lk] at hLk'
          obtain rfl := Option.some.inj hLk'
          right
          refine ⟨hR'Sz, Or.inr ?_⟩
          rw [hR'Rd]
          exact hRMag4
        · rw [hFrame k hk1] at hLk'
          exact hTyped k a' hLk' hOwn'
      · -- Op 5 (`CancelWithdraw`): CPI-agnostic
        obtain ⟨hOkEq, hRunEq⟩ := ops345_cpi_agnostic (cpi := cpi) S hIxPos (Or.inr (Or.inr hOp5))
        have hOk5 : insOk c pid ms sg ix = true := hOkEq.symm.trans hOk
        obtain ⟨recM, ownM, rest, r', hMs5, _, _, hRecSz5, hRMag5, _, hR'Lk, hR'Rd, hFrame⟩ :=
          cancelWithdrawClearsQueueAndResetsClock_proved.2 c pid ms sg ix S hLive hIxPos hOp5 hOk5
        have hR'Sz : r'.data.size = InsRecOff.size.toNat := by
          let q : QueueShape := ⟨recM.isWritable, ownM.isWritable, rest, false, false⟩
          have hMsQ : ms = cancelMetas recM.key ownM.key q := hMs5
          rw [hMsQ] at S hOk5 hR'Lk
          have hP := StrictInput.Prefix.ofLocal 2 S
          have hOut := cancel_refines (q := q) hP hOp5
          have hAccts : (runIns c pid (cancelMetas recM.key ownM.key q) sg ix).accts =
              (cancelContract c recM.key ownM.key).commit
                ⟨pid, cancelMetas recM.key ownM.key q, sg⟩ c := by
            rw [hOut.2, show Contract.succeeded (dispatch ACC_MEM_LO hP.slots.sPre) = true from hOk5]
            rfl
          rw [hAccts] at hR'Lk
          unfold Contract.commit at hR'Lk
          dsimp only at hR'Lk
          split at hR'Lk
          · split at hR'Lk
            · cases hR'Lk
            · obtain rfl := Option.some.inj hR'Lk
              exact (words_apply_data_size recM.key (cancelAction.fields c.slot).words
                c.acctOrEmpty).trans hRecSz5
          · rw [← hRecSz5]
            unfold Chain.acctOrEmpty
            rw [hR'Lk]
        intro k a' hLk' hOwn'
        rw [hRunEq] at hLk'
        by_cases hk1 : k = recM.key
        · subst hk1
          rw [hR'Lk] at hLk'
          obtain rfl := Option.some.inj hLk'
          right
          refine ⟨hR'Sz, Or.inr ?_⟩
          rw [hR'Rd]
          exact hRMag5
        · rw [hFrame k hk1] at hLk'
          exact hTyped k a' hLk' hOwn'
    · -- Failing tx rolls back: `runInsCpi = c`
      have hAcctsEq : (runInsCpi c pid ms sg ix cpi).accts = c.accts := by
        unfold runInsCpi executeChainTxnWithCpi
        dsimp only
        cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
        | err _ _ => rfl
        | ok u sP =>
          cases u
          exfalso
          apply hOk
          simp [insCpiOk, Contract.succeeded, hD]
      intro k a' hLk' hOwn'
      rw [hAcctsEq] at hLk'
      exact hTyped k a' hLk' hOwn'

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
