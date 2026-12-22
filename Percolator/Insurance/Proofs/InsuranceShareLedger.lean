/-
  Percolator.Insurance.Proofs.InsuranceShareLedger — Share-sum ledger (`Genesis` + all-op
  preservation across Ops 0..5 + unknown ≥ 6): `share_ledger_genesis : ShareLedgerGenesis`.
-/
import Percolator.Insurance.Proofs.InsuranceLedgerKit

namespace Percolator.Insurance.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.HandlerContract
open Percolator Percolator.InsuranceModule Percolator.Insurance.Audit

theorem share_ledger_genesis : ShareLedgerGenesis := by
  constructor
  · -- Part 1: Genesis from `Op 0 InitPool`
    intro c pid ms sg ix S hLive hPidNz hIx hOp hOk
    obtain ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, rest, p', hMsEq,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hP'Lk, _, _, _, hP'Rd,
      hFrame⟩ := initPoolCreatesBoundPool_proved c pid ms sg ix S hLive hIx hOp hOk
    obtain ⟨pool2, payer2, rest2, hMs2, _, hPayerPost, hPayerNonPid⟩ :=
      op0_payer_frame S hLive hPidNz hIx hOp hOk
    rw [hMsEq] at hMs2
    obtain ⟨rfl, hRest2⟩ := List.cons.inj hMs2
    obtain ⟨rfl, _⟩ := List.cons.inj hRest2
    refine ⟨pool, payer :: mkt :: dex :: quoteMint :: percProg :: sysProg :: rest, hMsEq, ?_⟩
    intro hNoRec
    refine ⟨List.nodup_nil, ?_, ?_⟩
    · intro k hIsRec
      by_cases hk0 : k = pool.key
      · subst hk0
        have hF := isInsReceipt_false_of_ne_magic (pid := pid) (pk := pool.key) hP'Lk (by
          change (InsPoolView.readBytes p'.data).magic ≠ MAGIC_INS_RECPT
          rw [hP'Rd]
          exact magic_pool_ne_recpt)
        rw [hF] at hIsRec
        cases hIsRec
      · by_cases hk1 : k = payer.key
        · subst hk1
          obtain ⟨a', hLk', hOwn', hSz', hMag', hPool'⟩ := isInsReceipt_true_iff.mp hIsRec
          by_cases hPrePid : ∃ a, c.accts payer.key = some a ∧ a.owner = pid
          · obtain ⟨a, hLk, hOwn⟩ := hPrePid
            obtain ⟨_, hDat''⟩ := hPayerPost a a' hLk hLk'
            have hPre := isInsReceipt_true_iff.mpr ⟨a, hLk, hOwn, hDat'' ▸ hSz',
              hDat'' ▸ hMag', hDat'' ▸ hPool'⟩
            rw [hNoRec payer.key] at hPre
            cases hPre
          · have hPreNP : ∀ a, c.accts payer.key = some a → a.owner ≠ pid := by
              intro a hLk hOwn
              exact hPrePid ⟨a, hLk, hOwn⟩
            exact absurd hOwn' (hPayerNonPid hPreNP a' hLk')
        · have hEq := hFrame k hk0 hk1
          rw [isInsReceipt_eq_of_accts hEq, hNoRec k] at hIsRec
          cases hIsRec
    · exact Nat.zero_le _
  · -- Part 2: Preservation across ALL ops `0..5` + unknown `≥ 6`
    intro c pid targetPool keys ms sg ix cpi S hLive hPidNz hCoreDist hCpiNF hOp0Cpi hTgt hInv
    obtain ⟨pT, hPTLk, hPTOwn, hPTSz, hPTMag⟩ := hTgt
    obtain ⟨hKeysNd, hKeysCov, hSumLe⟩ := hInv
    by_cases hOk : insCpiOk c pid ms sg ix cpi = true
    · -- `ix.size > 0` and `byteArrayRead ix 0 < 6` (else `dispatch_rejects_unknown_opcode`)
      have hIxPos : 0 < ix.size := Classical.byContradiction fun h0 => by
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
        have hCases : op.toNat = 0 ∨ op.toNat = 1 ∨ op.toNat = 2 ∨
            op.toNat = 3 ∨ op.toNat = 4 ∨ op.toNat = 5 := by omega
        rcases hCases with h | h | h | h | h | h
        · exact Or.inl (UInt8.toNat_inj.mp h)
        · exact Or.inr (Or.inl (UInt8.toNat_inj.mp h))
        · exact Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.mp h)))))
      rcases hOpCases with hOp0 | hOp1 | hOp2 | hOp3 | hOp4 | hOp5
      · -- Op 0 (`InitPool`): `cpi = defaultCpiHandler`, `runInsCpi = runIns`
        have hCpiDef := hOp0Cpi hIxPos hOp0
        subst hCpiDef
        have hOk0 : insOk c pid ms sg ix = true := hOk
        obtain ⟨pool, payer, mkt, dex, quoteMint, percProg, sysProg, rest, p', hMsEq,
          _, _, _, _, _, _, _, _, hPoolPreOwn, _, _, _, _, _, _, _, _, _, _, _,
          hP'Lk, _, _, _, hP'Rd, hFrame⟩ :=
          initPoolCreatesBoundPool_proved c pid ms sg ix S hLive hIxPos hOp0 hOk0
        obtain ⟨pool2, payer2, rest2, hMs2, hPayerLive, hPayerPost, hPayerNonPid⟩ :=
          op0_payer_frame S hLive hPidNz hIxPos hOp0 hOk0
        rw [hMsEq] at hMs2
        obtain ⟨rfl, hRest2⟩ := List.cons.inj hMs2
        obtain ⟨rfl, _⟩ := List.cons.inj hRest2
        have hTgtNePool : targetPool ≠ pool.key := by
          intro hEq
          rw [hEq] at hPTLk
          have hOwn0 : (c.acctOrEmpty pool.key).owner = pid := by
            unfold Chain.acctOrEmpty
            rw [hPTLk]
            exact hPTOwn
          exact hPidNz (hOwn0.symm.trans hPoolPreOwn)
        -- `targetPool` keeps its exact data (`totalShares`)
        have hTgtData : (runIns c pid ms sg ix).acctOrEmpty targetPool =
            { (c.acctOrEmpty targetPool) with
              lamports := ((runIns c pid ms sg ix).acctOrEmpty targetPool).lamports } →
            (InsPoolView.readBytes ((runIns c pid ms sg ix).acctOrEmpty targetPool).data).totalShares =
              (InsPoolView.readBytes (c.acctOrEmpty targetPool).data).totalShares := by
          intro hEq
          rw [hEq]
        -- Helper: for ANY `k`, if `isInsReceipt c' pid targetPool k = true` then `c'.accts k`
        -- keeps the exact same `data` as `c.accts k`
        have hRecPres : ∀ k, isInsReceipt (runIns c pid ms sg ix) pid targetPool k = true →
            isInsReceipt c pid targetPool k = true ∧
            receiptSharesOf (runIns c pid ms sg ix) pid targetPool k =
              receiptSharesOf c pid targetPool k := by
          intro k hR'
          by_cases hk0 : k = pool.key
          · subst hk0
            have hF := isInsReceipt_false_of_ne_magic (pid := pid) (pk := targetPool) hP'Lk (by
              change (InsPoolView.readBytes p'.data).magic ≠ MAGIC_INS_RECPT
              rw [hP'Rd]
              exact magic_pool_ne_recpt)
            rw [hF] at hR'
            cases hR'
          · by_cases hk1 : k = payer.key
            · subst hk1
              obtain ⟨a', hLk', hOwn', hSz', hMag', hPool'⟩ := isInsReceipt_true_iff.mp hR'
              by_cases hPrePid : ∃ a, c.accts payer.key = some a ∧ a.owner = pid
              · obtain ⟨a, hLk, hOwn⟩ := hPrePid
                obtain ⟨_, hDat''⟩ := hPayerPost a a' hLk hLk'
                have hPre := isInsReceipt_true_iff.mpr ⟨a, hLk, hOwn, hDat'' ▸ hSz',
                  hDat'' ▸ hMag', hDat'' ▸ hPool'⟩
                refine ⟨hPre, ?_⟩
                unfold receiptSharesOf Chain.acctOrEmpty
                rw [hR', hPre, hLk', hLk, hDat'']
              · have hPreNP : ∀ a, c.accts payer.key = some a → a.owner ≠ pid := by
                  intro a hLk hOwn
                  exact hPrePid ⟨a, hLk, hOwn⟩
                exact absurd hOwn' (hPayerNonPid hPreNP a' hLk')
            · have hEq := hFrame k hk0 hk1
              exact ⟨(isInsReceipt_eq_of_accts hEq).symm.trans hR', receiptSharesOf_eq_of_accts hEq⟩
        have hTgtTot : (InsPoolView.readBytes ((runIns c pid ms sg ix).acctOrEmpty targetPool).data).totalShares =
            (InsPoolView.readBytes (c.acctOrEmpty targetPool).data).totalShares := by
          by_cases hT1 : targetPool = payer.key
          · subst hT1
            by_cases hWr : metaIsWritable ms payer.key = true
            · have hLam := hLive payer.key hWr pT hPTLk
              obtain ⟨a', hLk', _, hDat'⟩ := hPayerLive pT hPTLk hPTOwn hLam (by
            have : InsPoolOff.size.toNat = 168 := rfl
            omega)
              unfold Chain.acctOrEmpty
              rw [hLk', hPTLk, hDat']
            · have hRO : metaIsWritable ms payer.key = false := Bool.eq_false_iff.mpr hWr
              have hEq : (runIns c pid ms sg ix).accts payer.key = c.accts payer.key := by
                unfold runIns executeChainTxn
                dsimp only
                cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTx c ms sg ix pid) with
                | err _ _ => rfl
                | ok _ sP => exact commitTx_readOnly_eq c ms sg sP hRO
              unfold Chain.acctOrEmpty
              rw [hEq]
          · have hEq := hFrame targetPool hTgtNePool hT1
            unfold Chain.acctOrEmpty
            rw [hEq]
        refine ⟨keys, hKeysNd, fun k hR' => hKeysCov k (hRecPres k hR').1, ?_⟩
        change liveReceiptSum (runIns c pid ms sg ix) pid targetPool keys ≤
          (InsPoolView.readBytes ((runIns c pid ms sg ix).acctOrEmpty targetPool).data).totalShares.toNat
        rw [hTgtTot]
        refine Nat.le_trans (liveReceiptSum_le_of_pointwise fun k _ => ?_) hSumLe
        cases hR' : isInsReceipt (runIns c pid ms sg ix) pid targetPool k with
        | false =>
          unfold receiptSharesOf
          rw [hR']
          exact Nat.zero_le _
        | true => exact Nat.le_of_eq (hRecPres k hR').2
      · -- Op 1 (`Deposit`)
        obtain ⟨pool, receipt, owner, dex, mkt, srcTok, mint, vault, tok, core, rest, minted, newTotSh,
          p', r', hMsEq, _, hAmtPos, _, ⟨hPoolOwn, hPoolSz, hPoolMag, hPoolCore, _, _, _⟩,
          _, _, _, _, _, _, _, hRecOwn, hRecSz, _, hRecExist, _, hPricing, hP'Lk, hR'Lk, hP'Tot, hR'Sh⟩ :=
          deposit_zero_dilution_and_books c pid ms sg ix cpi S hLive hIxPos hOp1 hOk
        obtain ⟨pool2, receipt2, owner2, dex2, mkt2, srcTok2, mint2, vault2, tok2, core2, rest2,
          p'2, r'2, hMs2, hP'Lk2, hR'Lk2, hP'Own, hP'Sz, hP'Mag, _, hR'Own, hR'Sz, hR'Mag, hR'Pool,
          hR'NoWrap, hOtherFr⟩ :=
          op1_slot_frame S hLive hPidNz hIxPos hOp1 hOk
        have hMsEq2 := hMsEq.symm.trans hMs2
        simp only [List.cons.injEq] at hMsEq2
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMsEq2
        rw [hP'Lk] at hP'Lk2
        obtain rfl := Option.some.inj hP'Lk2
        rw [hR'Lk] at hR'Lk2
        obtain rfl := Option.some.inj hR'Lk2
        have hPidNeCore' : pid ≠ core.key := by
          obtain ⟨p0a, hP0Lk, hP0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hPoolOwn
          rw [hP0Eq] at hPoolSz hPoolMag hPoolCore
          have hNe := hCoreDist pool.key p0a hP0Lk (hP0Eq ▸ hPoolOwn) hPoolSz hPoolMag
          rw [hPoolCore] at hNe
          exact hNe.symm
        -- Every `k ∉ {pool.key, receipt.key}` preserves `isInsReceipt` & `receiptSharesOf`
        have hOtherPres : ∀ k, k ≠ pool.key → k ≠ receipt.key →
            isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool k = true →
            isInsReceipt c pid targetPool k = true ∧
            receiptSharesOf (runInsCpi c pid ms sg ix cpi) pid targetPool k =
              receiptSharesOf c pid targetPool k := by
          intro k hk0 hk1 hR'
          obtain ⟨a', hLk', hOwn', hSz', hMag', hPool'⟩ := isInsReceipt_true_iff.mp hR'
          obtain ⟨hLiveFr, hNF⟩ := hOtherFr hPidNeCore' k hk0 hk1
          by_cases hPrePid : ∃ a, c.accts k = some a ∧ a.owner = pid
          · obtain ⟨a, hLk, hOwn⟩ := hPrePid
            by_cases hWr : metaIsWritable ms k = true
            · have hLam := hLive k hWr a hLk
              obtain ⟨a'', hLk'', _, hDat''⟩ := hLiveFr a hLk hOwn hLam
              rw [hLk'] at hLk''
              obtain rfl := Option.some.inj hLk''
              have hPre := isInsReceipt_true_iff.mpr ⟨a, hLk, hOwn, hDat'' ▸ hSz',
                hDat'' ▸ hMag', hDat'' ▸ hPool'⟩
              refine ⟨hPre, ?_⟩
              unfold receiptSharesOf Chain.acctOrEmpty
              rw [hR', hPre, hLk', hLk, hDat'']
            · have hRO : metaIsWritable ms k = false := Bool.eq_false_iff.mpr hWr
              have hEq : (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
                unfold runInsCpi executeChainTxnWithCpi
                dsimp only
                cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
                | err _ _ => rfl
                | ok _ sP => exact commitTx_readOnly_eq c ms sg sP hRO
              exact ⟨(isInsReceipt_eq_of_accts hEq).symm.trans hR', receiptSharesOf_eq_of_accts hEq⟩
          · have hPreNP : ∀ a, c.accts k = some a → a.owner ≠ pid := by
              intro a hLk hOwn
              exact hPrePid ⟨a, hLk, hOwn⟩
            exact absurd hOwn' (hNF (hCpiNF hIxPos (by
              change op ≠ 0
              rw [hOp1]
              decide)) hPreNP a' hLk')
        have hPoolNotRec : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool pool.key = false :=
          isInsReceipt_false_of_ne_magic hP'Lk (by
            change (InsPoolView.readBytes p'.data).magic ≠ MAGIC_INS_RECPT
            rw [hP'Mag]
            exact magic_pool_ne_recpt)
        by_cases hSamePool : pool.key = targetPool
        · subst hSamePool
          -- Post-state `targetPool.totalShares = newTotSh`
          have hTotPost : (InsPoolView.readBytes
              ((runInsCpi c pid ms sg ix cpi).acctOrEmpty pool.key).data).totalShares = newTotSh := by
            unfold Chain.acctOrEmpty
            rw [hP'Lk]
            exact hP'Tot
          -- Post-state `receipt` is a live receipt for `pool.key`
          have hRecPostIs : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid pool.key receipt.key = true :=
            isInsReceipt_true_iff.mpr ⟨r', hR'Lk, hR'Own, hR'Sz, hR'Mag, hR'Pool⟩
          have hRecPostSh : receiptSharesOf (runInsCpi c pid ms sg ix cpi) pid pool.key receipt.key =
              (InsReceiptView.readBytes r'.data).shares.toNat := by
            unfold receiptSharesOf Chain.acctOrEmpty
            rw [hRecPostIs, hR'Lk]
            simp only [↓reduceIte]
          have hOtherLe : ∀ k, k ≠ receipt.key →
              receiptSharesOf (runInsCpi c pid ms sg ix cpi) pid pool.key k ≤
              receiptSharesOf c pid pool.key k := by
            intro k hk1
            by_cases hk0 : k = pool.key
            · subst hk0
              unfold receiptSharesOf
              rw [hPoolNotRec]
              exact Nat.zero_le _
            · cases hR' : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid pool.key k with
              | false =>
                unfold receiptSharesOf
                rw [hR']
                exact Nat.zero_le _
              | true => exact Nat.le_of_eq (hOtherPres k hk0 hk1 hR').2
          have hRecShEq : (InsReceiptView.readBytes r'.data).shares.toNat =
              receiptSharesOf c pid pool.key receipt.key + minted.toNat := by
            by_cases hMag0 : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = 0
            · have hPreF : isInsReceipt c pid pool.key receipt.key = false := by
                cases hR0 : isInsReceipt c pid pool.key receipt.key with
                | false => rfl
                | true =>
                  obtain ⟨a, hLk, _, _, hM, _⟩ := isInsReceipt_true_iff.mp hR0
                  have : (c.acctOrEmpty receipt.key).data = a.data := by
                    unfold Chain.acctOrEmpty
                    rw [hLk]
                  rw [this, hM] at hMag0
                  exact absurd hMag0 (by decide)
              have hPre0 : receiptSharesOf c pid pool.key receipt.key = 0 := by
                unfold receiptSharesOf
                rw [hPreF]
                simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hPre0, Nat.zero_add, hR'Sh, ite_eq_left hMag0, UInt64.zero_add]
            · obtain ⟨hExMag, hExPool, _⟩ := hRecExist hMag0
              obtain ⟨r0a, hR0Lk, hR0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hRecOwn
              have hPreT : isInsReceipt c pid pool.key receipt.key = true :=
                isInsReceipt_true_iff.mpr ⟨r0a, hR0Lk, hR0Eq ▸ hRecOwn, hR0Eq ▸ hRecSz,
                  hR0Eq ▸ hExMag, hR0Eq ▸ hExPool⟩
              have hPreSh : receiptSharesOf c pid pool.key receipt.key =
                  (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares.toNat := by
                unfold receiptSharesOf
                rw [hPreT]
                simp only [↓reduceIte]
              rw [hPreSh]
              rw [hR'Sh, ite_eq_right hMag0] at hR'NoWrap ⊢
              have hNoOv : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares.toNat +
                  minted.toNat < 2 ^ 64 := Classical.byContradiction fun hGe => by
                have hGe64 : 2 ^ 64 ≤ (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares.toNat +
                    minted.toNat := Nat.not_lt.mp hGe
                have hMod : ((InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares +
                    minted).toNat =
                    (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares.toNat +
                    minted.toNat - 2 ^ 64 := by
                  have hSum : ((InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares +
                      minted).toNat =
                      ((InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares.toNat +
                      minted.toNat) % 2 ^ 64 := rfl
                  rw [hSum, Nat.mod_eq_sub_mod hGe64, Nat.mod_eq_of_lt (by
                    have := (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares.toNat_lt
                    have := minted.toNat_lt
                    omega)]
                have := minted.toNat_lt
                omega
              exact u64_add_toNat_noWrap hNoOv
          -- Two pricing subcases: first deposit (`p0.totalShares = 0`) vs subsequent (`newTotSh = p0 + minted`)
          have hNewTotBound :
              (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat + minted.toNat ≤
                newTotSh.toNat := by
            rcases hPricing with ⟨hTot0, hGtDead, hMintEq, hNavNW, hNewEq⟩ |
              ⟨_, _, _, _, hTotNW, hNewEq, _, _⟩
            · rw [hTot0, UInt64.toNat_zero, Nat.zero_add, hNewEq, u64_add_toNat_noWrap hNavNW,
                hMintEq, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hGtDead)]
              omega
            · rw [hNewEq, u64_add_toNat_noWrap hTotNW]
              exact Nat.le_refl _
          by_cases hMem : receipt.key ∈ keys
          · refine ⟨keys, hKeysNd, ?_, ?_⟩
            · intro k hR'
              by_cases hk1 : k = receipt.key
              · exact hk1 ▸ hMem
              · by_cases hk0 : k = pool.key
                · rw [hk0, hPoolNotRec] at hR'
                  cases hR'
                · exact hKeysCov k (hOtherPres k hk0 hk1 hR').1
            · rw [hTotPost]
              have hUp := liveReceiptSum_update_mem hKeysNd hMem fun k _ hne => hOtherLe k hne
              rw [hRecPostSh, hRecShEq] at hUp
              omega
          · refine ⟨receipt.key :: keys, List.nodup_cons.mpr ⟨hMem, hKeysNd⟩, ?_, ?_⟩
            · intro k hR'
              by_cases hk1 : k = receipt.key
              · exact hk1 ▸ List.mem_cons_self
              · by_cases hk0 : k = pool.key
                · rw [hk0, hPoolNotRec] at hR'
                  cases hR'
                · exact List.mem_cons_of_mem _ (hKeysCov k (hOtherPres k hk0 hk1 hR').1)
            · rw [hTotPost, liveReceiptSum_cons, hRecPostSh, hRecShEq]
              have hPreF : isInsReceipt c pid pool.key receipt.key = false := by
                cases hR0 : isInsReceipt c pid pool.key receipt.key with
                | false => rfl
                | true => exact absurd (hKeysCov receipt.key hR0) hMem
              have hPre0 : receiptSharesOf c pid pool.key receipt.key = 0 := by
                unfold receiptSharesOf
                rw [hPreF]
                simp only [Bool.false_eq_true, ↓reduceIte]
              have hRestLe : liveReceiptSum (runInsCpi c pid ms sg ix cpi) pid pool.key keys ≤
                  liveReceiptSum c pid pool.key keys :=
                liveReceiptSum_le_of_pointwise fun k hk => hOtherLe k (fun hEq => hMem (hEq ▸ hk))
              omega
        · -- `pool.key ≠ targetPool`: `targetPool` is unchanged, `receipt` is bound to `pool.key ≠ targetPool`
          have hTgtNeRec : targetPool ≠ receipt.key := by
            intro hEq
            subst hEq
            have hR0Mag : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic = MAGIC_INS_POOL := by
              unfold Chain.acctOrEmpty
              rw [hPTLk]
              exact hPTMag
            have hNz : (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).magic ≠ 0 := by
              rw [hR0Mag]
              decide
            obtain ⟨hM, _, _⟩ := hRecExist hNz
            rw [hR0Mag] at hM
            exact magic_pool_ne_recpt hM
          have hRecNotTgt : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool receipt.key = false :=
            isInsReceipt_false_of_ne_pool hR'Lk (by
              rw [hR'Pool]
              exact hSamePool)
          have hTgtTot : (InsPoolView.readBytes
              ((runInsCpi c pid ms sg ix cpi).acctOrEmpty targetPool).data).totalShares =
              (InsPoolView.readBytes (c.acctOrEmpty targetPool).data).totalShares := by
            by_cases hWr : metaIsWritable ms targetPool = true
            · have hLam := hLive targetPool hWr pT hPTLk
              obtain ⟨a', hLk', _, hDat'⟩ :=
                (hOtherFr hPidNeCore' targetPool (Ne.symm hSamePool) hTgtNeRec).1 pT hPTLk hPTOwn hLam
              unfold Chain.acctOrEmpty
              rw [hLk', hPTLk, hDat']
            · have hRO : metaIsWritable ms targetPool = false := Bool.eq_false_iff.mpr hWr
              have hEq : (runInsCpi c pid ms sg ix cpi).accts targetPool = c.accts targetPool := by
                unfold runInsCpi executeChainTxnWithCpi
                dsimp only
                cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
                | err _ _ => rfl
                | ok _ sP => exact commitTx_readOnly_eq c ms sg sP hRO
              unfold Chain.acctOrEmpty
              rw [hEq]
          refine ⟨keys, hKeysNd, ?_, ?_⟩
          · intro k hR'
            by_cases hk0 : k = pool.key
            · rw [hk0, hPoolNotRec] at hR'
              cases hR'
            · by_cases hk1 : k = receipt.key
              · rw [hk1, hRecNotTgt] at hR'
                cases hR'
              · exact hKeysCov k (hOtherPres k hk0 hk1 hR').1
          · rw [hTgtTot]
            refine Nat.le_trans (liveReceiptSum_le_of_pointwise fun k _ => ?_) hSumLe
            by_cases hk0 : k = pool.key
            · subst hk0
              unfold receiptSharesOf
              rw [hPoolNotRec]
              exact Nat.zero_le _
            · by_cases hk1 : k = receipt.key
              · subst hk1
                unfold receiptSharesOf
                rw [hRecNotTgt]
                exact Nat.zero_le _
              · cases hR' : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool k with
                | false =>
                  unfold receiptSharesOf
                  rw [hR']
                  exact Nat.zero_le _
                | true => exact Nat.le_of_eq (hOtherPres k hk0 hk1 hR').2
      · -- Op 2 (`Withdraw`)
        obtain ⟨pool, receipt, owner, dex, mkt, dest, mint, vault, tok, core, rest, p', r',
          hMsEq, _, _, hPoolB, hRecB, _, hBurnLeRec, hRecLeTot, _, _, _, _, _, _, _,
          hP'Lk, hR'Lk, hP'Rd, hR'Rd, _⟩ :=
          withdraw_cash_only_and_bounds c pid ms sg ix cpi S hLive hIxPos hOp2 hOk
        obtain ⟨pool2, receipt2, owner2, dex2, mkt2, dest2, mint2, vault2, tok2, core2, rest2,
          p'2, r'2, hMs2, hP'Lk2, hR'Lk2, hFrame2⟩ :=
          op2_slot_frame S hLive hPidNz hIxPos hOp2 hOk
        have hMsEq2 := hMsEq.symm.trans hMs2
        simp only [List.cons.injEq] at hMsEq2
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMsEq2
        rw [hP'Lk] at hP'Lk2
        obtain rfl := Option.some.inj hP'Lk2
        rw [hR'Lk] at hR'Lk2
        obtain rfl := Option.some.inj hR'Lk2
        have hPidNeCore : pid ≠ core.key := by
          obtain ⟨p0a, hP0Lk, hP0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hPoolB.1
          have hNe := hCoreDist pool.key p0a hP0Lk (hP0Eq ▸ hPoolB.1) (hP0Eq ▸ hPoolB.2.1)
            (hP0Eq ▸ hPoolB.2.2.1)
          rw [← hP0Eq, hPoolB.2.2.2.1] at hNe
          exact hNe.symm
        obtain ⟨hP'Own, hP'Sz, hR'Own, hR'Sz, hOtherFr⟩ := hFrame2 hPidNeCore
        have hOtherPres : ∀ k, k ≠ pool.key → k ≠ receipt.key →
            isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool k = true →
            isInsReceipt c pid targetPool k = true ∧
            receiptSharesOf (runInsCpi c pid ms sg ix cpi) pid targetPool k =
              receiptSharesOf c pid targetPool k := by
          intro k hk0 hk1 hR'
          obtain ⟨a', hLk', hOwn', hSz', hMag', hPool'⟩ := isInsReceipt_true_iff.mp hR'
          obtain ⟨hLiveFr, hNF⟩ := hOtherFr k hk0 hk1
          by_cases hPrePid : ∃ a, c.accts k = some a ∧ a.owner = pid
          · obtain ⟨a, hLk, hOwn⟩ := hPrePid
            by_cases hWr : metaIsWritable ms k = true
            · have hLam := hLive k hWr a hLk
              obtain ⟨a'', hLk'', _, hDat''⟩ := hLiveFr a hLk hOwn hLam
              rw [hLk'] at hLk''
              obtain rfl := Option.some.inj hLk''
              have hPre := isInsReceipt_true_iff.mpr ⟨a, hLk, hOwn, hDat'' ▸ hSz',
                hDat'' ▸ hMag', hDat'' ▸ hPool'⟩
              refine ⟨hPre, ?_⟩
              unfold receiptSharesOf Chain.acctOrEmpty
              rw [hR', hPre, hLk', hLk, hDat'']
            · have hRO : metaIsWritable ms k = false := Bool.eq_false_iff.mpr hWr
              have hEq : (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
                unfold runInsCpi executeChainTxnWithCpi
                dsimp only
                cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
                | err _ _ => rfl
                | ok _ sP => exact commitTx_readOnly_eq c ms sg sP hRO
              exact ⟨(isInsReceipt_eq_of_accts hEq).symm.trans hR', receiptSharesOf_eq_of_accts hEq⟩
          · have hPreNP : ∀ a, c.accts k = some a → a.owner ≠ pid := by
              intro a hLk hOwn
              exact hPrePid ⟨a, hLk, hOwn⟩
            exact absurd hOwn' (hNF (hCpiNF hIxPos (by
              change op ≠ 0
              rw [hOp2]
              decide)) hPreNP a' hLk')
        have hPoolNotRec : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool pool.key = false :=
          isInsReceipt_false_of_ne_magic hP'Lk (by
            change (InsPoolView.readBytes p'.data).magic ≠ MAGIC_INS_RECPT
            rw [hP'Rd]
            unfold withdrawnPool
            dsimp only
            rw [hPoolB.2.2.1]
            exact magic_pool_ne_recpt)
        by_cases hSamePool : pool.key = targetPool
        · subst hSamePool
          obtain ⟨r0a, hR0Lk, hR0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hRecB.1
          have hRecPreIs : isInsReceipt c pid pool.key receipt.key = true :=
            isInsReceipt_true_iff.mpr ⟨r0a, hR0Lk, hR0Eq ▸ hRecB.1, hR0Eq ▸ hRecB.2.1,
              hR0Eq ▸ hRecB.2.2.1, hR0Eq ▸ hRecB.2.2.2.1⟩
          have hRecMem : receipt.key ∈ keys := hKeysCov receipt.key hRecPreIs
          have hRecPreSh : receiptSharesOf c pid pool.key receipt.key =
              (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares.toNat := by
            unfold receiptSharesOf
            rw [hRecPreIs]
            simp only [↓reduceIte]
          have hRecPostIs : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid pool.key receipt.key = true :=
            isInsReceipt_true_iff.mpr ⟨r', hR'Lk, hR'Own, hR'Sz,
              by
                rw [hR'Rd]
                exact hRecB.2.2.1,
              by
                rw [hR'Rd]
                exact hRecB.2.2.2.1⟩
          have hRecPostSh : receiptSharesOf (runInsCpi c pid ms sg ix cpi) pid pool.key receipt.key =
              (InsReceiptView.readBytes (c.acctOrEmpty receipt.key).data).shares.toNat -
              (byteArrayReadU64 ix 1).toNat := by
            unfold receiptSharesOf Chain.acctOrEmpty
            rw [hRecPostIs, hR'Lk, hR'Rd]
            unfold withdrawnReceipt
            dsimp only
            exact UInt64.toNat_sub_of_le _ _ hBurnLeRec
          have hTotPost : (InsPoolView.readBytes
              ((runInsCpi c pid ms sg ix cpi).acctOrEmpty pool.key).data).totalShares.toNat =
              (InsPoolView.readBytes (c.acctOrEmpty pool.key).data).totalShares.toNat -
              (byteArrayReadU64 ix 1).toNat := by
            unfold Chain.acctOrEmpty
            rw [hP'Lk, hP'Rd]
            unfold withdrawnPool
            dsimp only
            exact UInt64.toNat_sub_of_le _ _ (UInt64.le_trans hBurnLeRec hRecLeTot)
          have hBurnLeSum : (byteArrayReadU64 ix 1).toNat ≤ liveReceiptSum c pid pool.key keys := by
            have h1 := receiptSharesOf_le_liveReceiptSum (c := c) (pid := pid) (pk := pool.key) hRecMem
            rw [hRecPreSh] at h1
            have h2 := UInt64.le_iff_toNat_le.mp hBurnLeRec
            omega
          have hUp := liveReceiptSum_update_mem (c1 := c) (c2 := runInsCpi c pid ms sg ix cpi)
            (pid := pid) (pk := pool.key) hKeysNd hRecMem fun k _ hne => by
            by_cases hk0 : k = pool.key
            · subst hk0
              unfold receiptSharesOf
              rw [hPoolNotRec]
              exact Nat.zero_le _
            · cases hR' : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid pool.key k with
              | false =>
                unfold receiptSharesOf
                rw [hR']
                exact Nat.zero_le _
              | true => exact Nat.le_of_eq (hOtherPres k hk0 hne hR').2
          refine ⟨keys, hKeysNd, ?_, ?_⟩
          · intro k hR'
            by_cases hk1 : k = receipt.key
            · exact hk1 ▸ hRecMem
            · by_cases hk0 : k = pool.key
              · rw [hk0, hPoolNotRec] at hR'
                cases hR'
              · exact hKeysCov k (hOtherPres k hk0 hk1 hR').1
          · rw [hTotPost]
            rw [hRecPostSh, hRecPreSh] at hUp
            have h2 := UInt64.le_iff_toNat_le.mp hBurnLeRec
            have h3 := UInt64.le_iff_toNat_le.mp hRecLeTot
            omega
        · -- `pool.key ≠ targetPool`
          have hTgtNeRec : targetPool ≠ receipt.key := by
            intro hEq
            subst hEq
            have hM := hRecB.2.2.1
            unfold Chain.acctOrEmpty at hM
            rw [hPTLk] at hM
            change (InsPoolView.readBytes pT.data).magic = MAGIC_INS_RECPT at hM
            rw [hPTMag] at hM
            exact magic_pool_ne_recpt hM
          have hRecNotTgt : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool receipt.key = false :=
            isInsReceipt_false_of_ne_pool hR'Lk (by
              rw [hR'Rd]
              unfold withdrawnReceipt
              dsimp only
              rw [hRecB.2.2.2.1]
              exact hSamePool)
          have hTgtTot : (InsPoolView.readBytes
              ((runInsCpi c pid ms sg ix cpi).acctOrEmpty targetPool).data).totalShares =
              (InsPoolView.readBytes (c.acctOrEmpty targetPool).data).totalShares := by
            by_cases hWr : metaIsWritable ms targetPool = true
            · have hLam := hLive targetPool hWr pT hPTLk
              obtain ⟨a', hLk', _, hDat'⟩ :=
                (hOtherFr targetPool (Ne.symm hSamePool) hTgtNeRec).1 pT hPTLk hPTOwn hLam
              unfold Chain.acctOrEmpty
              rw [hLk', hPTLk, hDat']
            · have hRO : metaIsWritable ms targetPool = false := Bool.eq_false_iff.mpr hWr
              have hEq : (runInsCpi c pid ms sg ix cpi).accts targetPool = c.accts targetPool := by
                unfold runInsCpi executeChainTxnWithCpi
                dsimp only
                cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
                | err _ _ => rfl
                | ok _ sP => exact commitTx_readOnly_eq c ms sg sP hRO
              unfold Chain.acctOrEmpty
              rw [hEq]
          refine ⟨keys, hKeysNd, ?_, ?_⟩
          · intro k hR'
            by_cases hk0 : k = pool.key
            · rw [hk0, hPoolNotRec] at hR'
              cases hR'
            · by_cases hk1 : k = receipt.key
              · rw [hk1, hRecNotTgt] at hR'
                cases hR'
              · exact hKeysCov k (hOtherPres k hk0 hk1 hR').1
          · rw [hTgtTot]
            refine Nat.le_trans (liveReceiptSum_le_of_pointwise fun k _ => ?_) hSumLe
            by_cases hk0 : k = pool.key
            · subst hk0
              unfold receiptSharesOf
              rw [hPoolNotRec]
              exact Nat.zero_le _
            · by_cases hk1 : k = receipt.key
              · subst hk1
                unfold receiptSharesOf
                rw [hRecNotTgt]
                exact Nat.zero_le _
              · cases hR' : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool k with
                | false =>
                  unfold receiptSharesOf
                  rw [hR']
                  exact Nat.zero_le _
                | true => exact Nat.le_of_eq (hOtherPres k hk0 hk1 hR').2
      · -- Op 3 (`CloseReceipt`): CPI-agnostic
        obtain ⟨hOkEq, hAcctsEq⟩ := ops345_cpi_agnostic S hIxPos (Or.inl hOp3)
        rw [hOkEq] at hOk
        obtain ⟨receipt, owner, rest, hMsEq, _, _, hRecOwn, _, hRecMag, _, _, hReap, hCredit, hOther⟩ :=
          closeReceiptReapsEmptyAndRefundsRent_proved.2 c pid ms sg ix S hLive hIxPos hOp3 hOk
        obtain ⟨hNoWrap, hWrMeta0⟩ := op3_lamports_no_wrap S hIxPos hOp3 hOk hMsEq
        obtain ⟨r0a, hR0Lk, hR0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hRecOwn
        have hR0LamNz : r0a.lamports ≠ 0 := hLive receipt.key hWrMeta0 r0a hR0Lk
        have hSumNz : (c.acctOrEmpty owner.key).lamports + (c.acctOrEmpty receipt.key).lamports ≠ 0 := by
          intro hZ
          have hN := u64_add_toNat_noWrap hNoWrap
          rw [hZ, UInt64.toNat_zero, hR0Eq] at hN
          have : r0a.lamports.toNat = 0 := by omega
          exact hR0LamNz (UInt64.toNat_inj.mp this)
        have hOwnPost := hCredit hSumNz
        have hTgtNeRec : targetPool ≠ receipt.key := by
          intro hEq
          subst hEq
          unfold Chain.acctOrEmpty at hRecMag
          rw [hPTLk] at hRecMag
          change (InsPoolView.readBytes pT.data).magic = MAGIC_INS_RECPT at hRecMag
          rw [hPTMag] at hRecMag
          exact magic_pool_ne_recpt hRecMag
        have hRecF : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool receipt.key = false := by
          unfold isInsReceipt
          rw [hAcctsEq, hReap]
        have hOwnPres : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool owner.key =
              isInsReceipt c pid targetPool owner.key ∧
            receiptSharesOf (runInsCpi c pid ms sg ix cpi) pid targetPool owner.key =
              receiptSharesOf c pid targetPool owner.key := by
          have hIs : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool owner.key =
              isInsReceipt c pid targetPool owner.key := by
            unfold isInsReceipt
            rw [hAcctsEq, hOwnPost]
            cases hLk : c.accts owner.key with
            | none =>
              simp only [Chain.acctOrEmpty, hLk]
              have hZ : (Pubkey.zero == pid) = false := beq_false_of_ne hPidNz.symm
              simp [hZ]
            | some a =>
              simp [Chain.acctOrEmpty, hLk]
          refine ⟨hIs, ?_⟩
          unfold receiptSharesOf
          rw [hIs]
          cases hI : isInsReceipt c pid targetPool owner.key with
          | false => rfl
          | true =>
            unfold Chain.acctOrEmpty
            rw [hAcctsEq, hOwnPost]
            rfl
        have hTgtTot : (InsPoolView.readBytes
            ((runInsCpi c pid ms sg ix cpi).acctOrEmpty targetPool).data).totalShares =
            (InsPoolView.readBytes (c.acctOrEmpty targetPool).data).totalShares := by
          by_cases hTO : targetPool = owner.key
          · subst hTO
            unfold Chain.acctOrEmpty
            rw [hAcctsEq, hOwnPost]
            rfl
          · unfold Chain.acctOrEmpty
            rw [hAcctsEq, hOther targetPool hTgtNeRec hTO]
        refine ⟨keys, hKeysNd, ?_, ?_⟩
        · intro k hR'
          by_cases hk0 : k = receipt.key
          · rw [hk0, hRecF] at hR'
            cases hR'
          · by_cases hk1 : k = owner.key
            · subst hk1
              rw [hOwnPres.1] at hR'
              exact hKeysCov owner.key hR'
            · have hEq : (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
                rw [hAcctsEq]
                exact hOther k hk0 hk1
              exact hKeysCov k ((isInsReceipt_eq_of_accts hEq).symm.trans hR')
        · rw [hTgtTot]
          refine Nat.le_trans (liveReceiptSum_le_of_pointwise fun k _ => ?_) hSumLe
          by_cases hk0 : k = receipt.key
          · subst hk0
            unfold receiptSharesOf
            rw [hRecF]
            exact Nat.zero_le _
          · by_cases hk1 : k = owner.key
            · subst hk1
              exact Nat.le_of_eq hOwnPres.2
            · have hEq : (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
                rw [hAcctsEq]
                exact hOther k hk0 hk1
              exact Nat.le_of_eq (receiptSharesOf_eq_of_accts hEq)
      · -- Op 4 (`RequestWithdraw`): CPI-agnostic, preserves `receipt.shares` & `pool`, all other accounts unchanged
        obtain ⟨hOkEq, hAcctsEq⟩ := ops345_cpi_agnostic S hIxPos (Or.inr (Or.inl hOp4))
        rw [hOkEq] at hOk
        obtain ⟨pool, receipt, owner, mkt, rest, rec', _, _, _, _, _, _, _, _, _,
          hRecOwn, hRecSz, hRecMag, hRecPool, _, _, _, _, _, hRec'Lk, hRec'Rd, _, hOther⟩ :=
          requestWithdrawLocksQueueAndExitCap_proved.2 c pid ms sg ix S hLive hIxPos hOp4 hOk
        have hTgtNeRec : targetPool ≠ receipt.key := by
          intro hEq
          subst hEq
          unfold Chain.acctOrEmpty at hRecMag
          rw [hPTLk] at hRecMag
          change (InsPoolView.readBytes pT.data).magic = MAGIC_INS_RECPT at hRecMag
          rw [hPTMag] at hRecMag
          exact magic_pool_ne_recpt hRecMag
        have hTgtTot : (InsPoolView.readBytes
            ((runInsCpi c pid ms sg ix cpi).acctOrEmpty targetPool).data).totalShares =
            (InsPoolView.readBytes (c.acctOrEmpty targetPool).data).totalShares := by
          unfold Chain.acctOrEmpty
          rw [hAcctsEq, hOther targetPool hTgtNeRec]
        have hRecPres : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool receipt.key = true →
            isInsReceipt c pid targetPool receipt.key = true ∧
            receiptSharesOf (runInsCpi c pid ms sg ix cpi) pid targetPool receipt.key =
              receiptSharesOf c pid targetPool receipt.key := by
          intro hR'
          obtain ⟨a', hLk', _, _, _, hPool'⟩ := isInsReceipt_true_iff.mp hR'
          rw [hAcctsEq, hRec'Lk] at hLk'
          obtain rfl := Option.some.inj hLk'
          rw [hRec'Rd] at hPool'
          obtain ⟨r0a, hR0Lk, hR0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hRecOwn
          have hPre : isInsReceipt c pid targetPool receipt.key = true :=
            isInsReceipt_true_iff.mpr ⟨r0a, hR0Lk, hR0Eq ▸ hRecOwn, hR0Eq ▸ hRecSz,
              hR0Eq ▸ hRecMag, hR0Eq ▸ hPool'⟩
          refine ⟨hPre, ?_⟩
          unfold receiptSharesOf Chain.acctOrEmpty
          rw [hR', hPre, hAcctsEq, hRec'Lk, hR0Lk, hRec'Rd, ← hR0Eq]
          rfl
        refine ⟨keys, hKeysNd, ?_, ?_⟩
        · intro k hR'
          by_cases hk : k = receipt.key
          · subst hk
            exact hKeysCov receipt.key (hRecPres hR').1
          · have hEq : (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
              rw [hAcctsEq]
              exact hOther k hk
            exact hKeysCov k ((isInsReceipt_eq_of_accts hEq).symm.trans hR')
        · rw [hTgtTot]
          refine Nat.le_trans (liveReceiptSum_le_of_pointwise fun k _ => ?_) hSumLe
          by_cases hk : k = receipt.key
          · subst hk
            cases hR' : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool receipt.key with
            | false =>
              unfold receiptSharesOf
              rw [hR']
              exact Nat.zero_le _
            | true => exact Nat.le_of_eq (hRecPres hR').2
          · have hEq : (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
              rw [hAcctsEq]
              exact hOther k hk
            exact Nat.le_of_eq (receiptSharesOf_eq_of_accts hEq)
      · -- Op 5 (`CancelWithdraw`): CPI-agnostic, preserves `receipt.shares` & `pool`, all other accounts unchanged
        obtain ⟨hOkEq, hAcctsEq⟩ := ops345_cpi_agnostic S hIxPos (Or.inr (Or.inr hOp5))
        rw [hOkEq] at hOk
        obtain ⟨receipt, owner, rest, rec', _, _, hRecOwn, hRecSz, hRecMag, _, hRec'Lk, hRec'Rd, hOther⟩ :=
          cancelWithdrawClearsQueueAndResetsClock_proved.2 c pid ms sg ix S hLive hIxPos hOp5 hOk
        have hTgtNeRec : targetPool ≠ receipt.key := by
          intro hEq
          subst hEq
          unfold Chain.acctOrEmpty at hRecMag
          rw [hPTLk] at hRecMag
          change (InsPoolView.readBytes pT.data).magic = MAGIC_INS_RECPT at hRecMag
          rw [hPTMag] at hRecMag
          exact magic_pool_ne_recpt hRecMag
        have hTgtTot : (InsPoolView.readBytes
            ((runInsCpi c pid ms sg ix cpi).acctOrEmpty targetPool).data).totalShares =
            (InsPoolView.readBytes (c.acctOrEmpty targetPool).data).totalShares := by
          unfold Chain.acctOrEmpty
          rw [hAcctsEq, hOther targetPool hTgtNeRec]
        have hRecPres : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool receipt.key = true →
            isInsReceipt c pid targetPool receipt.key = true ∧
            receiptSharesOf (runInsCpi c pid ms sg ix cpi) pid targetPool receipt.key =
              receiptSharesOf c pid targetPool receipt.key := by
          intro hR'
          obtain ⟨a', hLk', _, _, _, hPool'⟩ := isInsReceipt_true_iff.mp hR'
          rw [hAcctsEq, hRec'Lk] at hLk'
          obtain rfl := Option.some.inj hLk'
          rw [hRec'Rd] at hPool'
          obtain ⟨r0a, hR0Lk, hR0Eq⟩ := acct_some_of_owner_ne_zero hPidNz hRecOwn
          have hPre : isInsReceipt c pid targetPool receipt.key = true :=
            isInsReceipt_true_iff.mpr ⟨r0a, hR0Lk, hR0Eq ▸ hRecOwn, hR0Eq ▸ hRecSz,
              hR0Eq ▸ hRecMag, hR0Eq ▸ hPool'⟩
          refine ⟨hPre, ?_⟩
          unfold receiptSharesOf Chain.acctOrEmpty
          rw [hR', hPre, hAcctsEq, hRec'Lk, hR0Lk, hRec'Rd, ← hR0Eq]
          rfl
        refine ⟨keys, hKeysNd, ?_, ?_⟩
        · intro k hR'
          by_cases hk : k = receipt.key
          · subst hk
            exact hKeysCov receipt.key (hRecPres hR').1
          · have hEq : (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
              rw [hAcctsEq]
              exact hOther k hk
            exact hKeysCov k ((isInsReceipt_eq_of_accts hEq).symm.trans hR')
        · rw [hTgtTot]
          refine Nat.le_trans (liveReceiptSum_le_of_pointwise fun k _ => ?_) hSumLe
          by_cases hk : k = receipt.key
          · subst hk
            cases hR' : isInsReceipt (runInsCpi c pid ms sg ix cpi) pid targetPool receipt.key with
            | false =>
              unfold receiptSharesOf
              rw [hR']
              exact Nat.zero_le _
            | true => exact Nat.le_of_eq (hRecPres hR').2
          · have hEq : (runInsCpi c pid ms sg ix cpi).accts k = c.accts k := by
              rw [hAcctsEq]
              exact hOther k hk
            exact Nat.le_of_eq (receiptSharesOf_eq_of_accts hEq)
    · -- Failed tx (`insCpiOk = false`): `runInsCpi = c`
      have hEq : runInsCpi c pid ms sg ix cpi = c := by
        unfold runInsCpi executeChainTxnWithCpi
        unfold insCpiOk Contract.succeeded at hOk
        dsimp only
        cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid cpi) with
        | err _ _ => rfl
        | ok _ _ =>
          rw [hD] at hOk
          exact absurd rfl hOk
      rw [hEq]
      exact ⟨keys, hKeysNd, hKeysCov, hSumLe⟩

end Percolator.Insurance.Proofs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Insurance.Proofs."
