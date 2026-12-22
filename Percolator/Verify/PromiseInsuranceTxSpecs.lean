import Percolator.Verify.AbstractInsuranceSpecs
/-!
# Insurance and buffer pool deposit/withdraw specs on a serialized transaction (issue #201)
`Deposit` checks `isWritable mkt` on entry, and `Withdraw` checks it before its Core CPI, which runs exactly when the
payout is positive. On `serializeTxWithCpi` that byte is the market meta's writable flag, i.e. the pinned caller
privilege, so `accCallerWritable s mkt` is derived from the run and no spec below assumes it.
-/
open LeanSVM
open LeanSVM.Verify LeanSVM.Input
open Percolator.InsuranceModule Percolator.Verify.TypedModuleMathAndIns
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem_sub stackOnly_preserves_hdr stackOnly_of_memEqOutside)
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.AbstractInsuranceSpecs.Kit
set_option autoImplicit false
namespace Percolator.Verify.PromiseInsuranceTxSpecs
/-- `Deposit` rejects a duplicate or read-only market slot before anything else. -/
private theorem depositChecks {k : UInt8} {input : Ptr} {s s' : SvmState}
    (h : InsuranceModule.handleDepositK k input s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed input s ∧ s.mem a.market = ABI.nonDupMarker ∧
      s.readU8 (a.market + ABI.accIsWritableOffset) ≠ 0 := by
  unfold InsuranceModule.handleDepositK at h
  svm_symexec h using [InsuranceModule.requireNonDup, checkInsPool]
  exact ⟨⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩,
    ⟨hparse, UInt64.le_iff_toNat_le.mp hreq.1, hreq.2.elim (fun e => Nat.le_of_eq (congrArg UInt64.toNat e).symm)
      fun g => Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp g), hcursor, hcursor_1, hcursor_2, hcursor_3,
      hcursor_4, hcursor_5, hcursor_6, hcursor_7, hcursor_8⟩,
    ((AccountView.requireNonDup_ok_iff ..).mp hrequireNonDup_4).1, hreq_5⟩
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {txIx : ByteArray} {txPid : Pubkey}
  {cpi : VerifyCpiHandler}
local notation "txS" => serializeTxWithCpi c metas signers txIx txPid cpi
/-- On a serialized transaction a non-duplicate market slot with its writable byte set is caller-writable. -/
private theorem marketWritable {s : SvmState} (hB : AgaveTxBounds c metas signers txIx) (hs : s = txS)
    {a : InsLiquidityAccounts} (parse : a.Parsed ACC_MEM_LO s) (mark : s.mem a.market = ABI.nonDupMarker)
    (wr : s.readU8 (a.market + ABI.accIsWritableOffset) ≠ 0) : SplTokenSpecs.accCallerWritable s a.market = true := by
  subst hs
  have valid := hB.valid_input_withCpi txPid cpi
  obtain ⟨n, pool, receipt, owner, dex, mkt, tok, mint, vault, tokProg, core, ix, prog⟩ := a
  obtain ⟨hp, h10, -, c0, c1, c2, c3, -⟩ := parse
  cases valid.parseIxOnly_valid.symm.trans hp
  have len : 10 ≤ (txAccSpecs c metas signers).length := Nat.le_trans h10 (UInt64.toNat_ofNat' ▸ Nat.mod_le _ _)
  cases (valid.nextCursor_at (k := 0) (Nat.lt_of_lt_of_le (by decide) len)).symm.trans c0
  cases (valid.nextCursor_at (k := 1) (Nat.lt_of_lt_of_le (by decide) len)).symm.trans c1
  cases (valid.nextCursor_at (k := 2) (Nat.lt_of_lt_of_le (by decide) len)).symm.trans c2
  cases (valid.nextCursor_at (k := 3) (Nat.lt_of_lt_of_le (by decide) len)).symm.trans c3
  have nd := nonDup_of_marker_on_validInput valid (k := 4) (Nat.lt_of_lt_of_le (by decide) len) mark
  have lt : 4 < metas.length := Nat.lt_of_lt_of_le (by decide) (txAccSpecs_length c metas signers ▸ len)
  exact (SplTokenSpecs.accCallerWritable_iff_metaIsWritable c metas signers txIx txPid hB rfl lt nd).mpr
    ((serializeTx_isWritable_iff c metas signers txIx txPid hB lt nd).mp wr)
/-- What serialization fixes: full stack, no linked callees, and the given CPI handler. -/
private theorem txFacts {s : SvmState} (hs : s = txS) : 888 < s.stackSp.toNat ∧
    s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ s.linkedCalleeProgs = [] ∧ s.cpiHandler = cpi := by
  subst hs
  exact ⟨(by decide : 888 < STACK_MEM_HI.toNat), Nat.le_refl _, rfl, rfl⟩
/-- `Withdraw` on a live market with a positive payout leaves the market slot caller-writable. -/
private theorem withdrawWritable {k : UInt8} {s s' : SvmState} (hB : AgaveTxBounds c metas signers txIx)
    (hs : s = txS) (h : InsuranceModule.handleWithdrawK k ACC_MEM_LO s = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed ACC_MEM_LO s ∧
      (accOwner s a.market = accKey s a.core →
       MktOff.size.toNat ≤ (s.readU64 (a.market + ABI.accDataLenOffset)).toNat →
       s.readU32 (a.market.dataPtr + MktOff.magic) = MAGIC_MARKET →
       s.readU64 (a.market.dataPtr + MktOff.marketId) = s.readU64 (a.pool.dataPtr + InsPoolOff.marketId) →
       InsWithdrawLayoutOk s a.pool a.receipt a.owner a.dex a.market a.token a.mint a.vault a.tokenProgram a.core →
       0 < withdrawPayoutNat s a.pool a.receipt a.market a.ix (poolCashOff k) →
       SplTokenSpecs.accCallerWritable s a.market = true) := by
  obtain ⟨hSpLo, hSpHi, -⟩ := txFacts hs
  obtain ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId,
    hparse, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hNdMkt, rd, curSlot, capLimit, livePayout, s1, plan,
    hR, hClk, hP, _⟩ := withdrawKPeel h
  obtain ⟨_, _, _, _, _, hEq1⟩ :=
    ins_clock_cpi (f := fun v => Pure.pure v) (r := curSlot) (s := s) (t := s1) (by omega)
      (CheckedDispatch.bind_ok hClk)
  obtain ⟨hSlotEq, hS1Eq⟩ := SvmStep.ok.inj hEq1
  subst hSlotEq
  subst hS1Eq
  have parse : InsLiquidityAccounts.Parsed
      ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId⟩ ACC_MEM_LO s :=
    ⟨hparse, h10, hIx9, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  refine ⟨_, parse, fun hMktOwn hMktLen hMktMag hMktId _ pos => marketWritable hB hs parse
    ((AccountView.requireNonDup_ok_iff ..).mp hNdMkt).1 ?_⟩
  have hInsLive : rd.ins = s.readU64 (mkt.dataPtr + poolCashOff k) := by
    have h1 : (decide (accOwner s mkt = accKey s percProg) &&
        decide (s.readU64 (mkt + ABI.accDataLenOffset) ≥ MktOff.size)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨hMktOwn, UInt64.le_iff_toNat_le.mpr hMktLen⟩
    have h2 : (s.readU32 (mkt.dataPtr + MktOff.magic) == MAGIC_MARKET &&
        s.readU64 (mkt.dataPtr + MktOff.marketId) == s.readU64 (pool.dataPtr + InsPoolOff.marketId)) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      exact ⟨hMktMag, hMktId⟩
    rw [hR.insEq, ite_eq_left h1, ite_eq_left h2]
  have hLiveEq : livePayout.toNat =
      MathSpecs.floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
        (s.readU64 (mkt.dataPtr + poolCashOff k)).toNat
        (s.readU64 (pool.dataPtr + InsPoolOff.totalShares)).toNat := by
    rw [hP.liveEq, hR.burnEq, hInsLive, hR.totEq]
  have hp : (if livePayout ≤ capLimit then livePayout else capLimit) = plan.payout := by
    rw [hP.planEq]
    rfl
  have hPayEq : plan.payout.toNat = withdrawPayoutNat s pool receipt mkt ix (poolCashOff k) := by
    simp only [withdrawPayoutNat]
    split
    · rename_i hd
      exact (congrArg UInt64.toNat ((cappedPayout hp).2.2
        (hP.capZero (hR.delayEq.trans (UInt64.toNat_inj.mp hd))))).trans hLiveEq
    · rename_i hd
      have hCapEq := (hP.capPos (hR.delayEq.symm ▸ Nat.pos_of_ne_zero hd)).2.2.2
      rw [hR.burnEq, hR.capEq, hR.pendEq] at hCapEq
      refine .trans ?_ (congr (congrArg min hLiveEq) hCapEq)
      rw [← hp, apply_ite UInt64.toNat, Nat.min_def]
      simp only [UInt64.le_iff_toNat_le]
  have hPos : 0 < plan.payout := (UInt64.lt_iff_toNat_lt (a := 0)).mpr (hPayEq.symm ▸ pos)
  exact bne_iff_ne.mp (hR.wMktEq ▸ (hP.gatesOk hPos).2.1)
/-- Issue #201, `Deposit` of either pool kind: the market is caller-writable, so `LiquidityLayout` alone suffices. -/
theorem tx_insDeposit_refines_gen {k : UInt8} {s' : SvmState} (hB : AgaveTxBounds c metas signers txIx)
    (hK : peekPoolKind ACC_MEM_LO txS = .ok k txS) (h : InsuranceModule.handleDeposit ACC_MEM_LO txS = .ok () s') :
    ∃ a : InsLiquidityAccounts, a.Parsed ACC_MEM_LO txS ∧ SplTokenSpecs.accCallerWritable txS a.market = true ∧
      (LiquidityLayout txS a.pool a.receipt a.dex a.market a.core
          [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram]
          [a.dex, a.market, a.owner, a.token, a.mint, a.vault, a.tokenProgram] →
        credit.contract (accKey txS a.core) cpi (poolDepositOp k) (poolCashOff k) →
        ∃ minted newTotSh : UInt64,
          let amount := (txS).readU64 (a.ix.ptr + 1)
          let cash := (txS).readU64 (a.market.dataPtr + poolCashOff k)
          let prior := recInitShares txS a.receipt.dataPtr
          let nav := if k = 0 then ((txS).readU64 (a.market.dataPtr + MktOff.insurance)).toNat +
              ((txS).readU64 (a.market.dataPtr + MktOff.insFronted)).toNat
            else ((txS).readU64 (a.market.dataPtr + MktOff.buffer)).toNat
          credit.allowed cash amount ∧ s'.readU64 (a.market.dataPtr + poolCashOff k) = credit.update cash amount ∧
          s'.readU64 (a.market.dataPtr + MktOff.insFronted) = (txS).readU64 (a.market.dataPtr + MktOff.insFronted) ∧
          s'.readU8 (a.market.dataPtr + MktOff.status) = (txS).readU8 (a.market.dataPtr + MktOff.status) ∧
          (s'.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat = newTotSh.toNat ∧
          (s'.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat = prior + minted.toNat ∧
          s'.readU64 (a.receipt.dataPtr + InsRecOff.startSlot) = (txS).slot ∧
          (s'.readU64 (a.receipt.dataPtr + InsRecOff.minShares)).toNat = (if prior = 0 then prior + minted.toNat
            else min ((txS).readU64 (a.receipt.dataPtr + InsRecOff.minShares)).toNat (prior + minted.toNat)) ∧
          DepositPricing amount.toNat ((txS).readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat nav
            minted.toNat newTotSh.toNat ∧
          ((txS).readU64 (a.pool.dataPtr + InsPoolOff.totalShares)).toNat ≤ newTotSh.toNat) := by
  have run := runOfPoolKind (g := handleDepositK) hK h
  obtain ⟨a, parse, mark, wr⟩ := depositChecks run
  obtain ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId, hp, hn, hl,
    c0, c1, c2, c3, c4, c5, c6, c7, c8, -, -, -, -, -, -, -, -, -, -, -, -, -, tail⟩ :=
    depositK_run ⟨Nat.le_trans (by decide : 16 ≤ 889) (txFacts rfl).1, (txFacts rfl).2.1⟩ run
  cases parse.unique (b := ⟨n, pool, receipt, owner, dex, mkt, srcTok, mint, vaultPda, tokProg, percProg, ix, progId⟩)
    ⟨hp, hn, hl, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩
  have writable := marketWritable hB rfl parse mark wr
  exact ⟨_, parse, writable, fun layout core =>
    tail (Nat.lt_trans (by decide : 672 < 888) (txFacts rfl).1) ⟨layout, writable⟩ rfl core⟩
set_option hygiene false in
local macro "txWithdrawGate% " rest:term : term =>
  `(insAccounts% destTok, parseIxOnly ACC_MEM_LO s = .ok (n, pool, ix, progId) s ∧ 10 ≤ n.toNat ∧
      9 ≤ ix.len.toNat ∧ cursorChain% destTok, poolChecks%
      accOwner s receipt = readPubkey s progId ∧
      s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = accKey s pool ∧
      readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = accKey s owner ∧
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       s.readU64 (AccountView.dataPtr mkt + MktOff.marketId) =
         s.readU64 (AccountView.dataPtr pool + InsPoolOff.marketId) →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       contract (accKey s percProg) cpi → ∃ payout : UInt64, $rest))
/-- `Kit.withdrawalRun` on a serialized transaction, with the caller-writable premise discharged by the run. -/
private theorem txWithdrawalRun {k : UInt8} {s s' : SvmState} {cashOff tag : UInt64} {op : UInt8}
    {contract : Pubkey → VerifyCpiHandler → Prop} (hB : AgaveTxBounds c metas signers txIx) (hs : s = txS)
    (offEq : cashOff = poolCashOff k) (opEq : op = poolWithdrawOp k) (tagEq : tag = poolTag k)
    (contractEq : contract = fun pid handler => CoreWithdrawCpiContract pid handler op cashOff)
    (hK : peekPoolKind ACC_MEM_LO s = .ok k s) (h : InsuranceModule.handleWithdraw ACC_MEM_LO s = .ok () s') :
    (txWithdrawGate% let burn := (s.readU64 (ix.ptr + 1)).toNat
       let rSh := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat
       let cd := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat
       let dly := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat
       let xCap := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout)).toNat
       let pend := (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)).toNat
       let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F := (s.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S := (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res := decide (s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       let I' := (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       let F' := (s'.readU64 (AccountView.dataPtr mkt + MktOff.insFronted)).toNat
       let S' := (s'.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)).toNat
       let res' := decide (s'.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_RESOLVED)
       0 < burn ∧ burn ≤ rSh ∧ rSh ≤ S ∧ 0 < S ∧
       (0 < cd → (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat + cd ≤ s.slot.toNat) ∧
       (payout.toNat ≤ mulDivNat burn I S ∧ (dly = 0 → payout.toNat = mulDivNat burn I S) ∧
        (0 < dly → payout.toNat ≤ mulDivNat burn xCap pend)) ∧ payout.toNat ≤ I ∧
       I' = I - payout.toNat ∧ F' = F ∧ S' = S - burn ∧ res' = res ∧
       (s'.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)).toNat = rSh - burn ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout) ∧
       (burn < S → (∀ maxFrontBps : Nat, InsPoolStep maxFrontBps (I, F, S, res) (I', F', S', res')) ∧
         I * S' ≤ I' * S ∧ (I + F) * S' ≤ (I' + F') * S)) ∧
    (txWithdrawGate% let I := (s.readU64 (AccountView.dataPtr mkt + cashOff)).toNat
       payout.toNat = withdrawPayoutNat s pool receipt mkt ix cashOff ∧ payout.toNat ≤ I ∧
       (s'.readU64 (AccountView.dataPtr mkt + cashOff)).toNat = I - payout.toNat ∧
       (0 < payout.toNat → PoolWithdrawalInvocation s percProg mkt pool op tag payout)) := by
  subst cashOff op tag contract
  obtain ⟨lo, hi, link, handler⟩ := txFacts hs
  obtain ⟨a, parse, writable⟩ := withdrawWritable hB hs (runOfPoolKind hK h)
  have run := withdrawalRun rfl rfl rfl rfl lo hi hK h
  refine And.imp ?_ ?_ ⟨run.2.2.1, run.2.2.2.2⟩
  all_goals
    rintro ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vault, tokProg, core, ix, progId, hp, hn, hl,
      c0, c1, c2, c3, c4, c5, c6, c7, c8, g0, g1, g2, g3, g4, g5, g6, g7, g8, ref⟩
    cases parse.unique (b := ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vault, tokProg, core, ix, progId⟩)
      ⟨hp, hn, hl, c0, c1, c2, c3, c4, c5, c6, c7, c8⟩
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hp, hn, hl, c0, c1, c2, c3, c4, c5, c6, c7, c8, g0, g1, g2, g3, g4,
      g5, g6, g7, g8, fun own len magic mktId layout core => ref own len magic mktId layout link (handler ▸ core)
        (writable own len magic mktId layout)⟩
/-- `compiled_withdraw_consumes_pending` on a serialized transaction, where no callee is linked. -/
private theorem txConsumeRun {k : UInt8} {s s' : SvmState} (hs : s = txS)
    (hK : peekPoolKind ACC_MEM_LO s = .ok k s) (h : InsuranceModule.handleWithdraw ACC_MEM_LO s = .ok () s') :
    insAccounts% destTok, parseIxOnly ACC_MEM_LO s = .ok (n, pool, ix, progId) s ∧ cursorChain% destTok,
      (accOwner s mkt = accKey s percProg → MktOff.size.toNat ≤ (s.readU64 (mkt + ABI.accDataLenOffset)).toNat →
       s.readU32 (AccountView.dataPtr mkt + MktOff.magic) = MAGIC_MARKET →
       InsWithdrawLayoutOk s pool receipt owner dex mkt destTok mint vaultPda tokProg percProg →
       CoreWithdrawCpiContract (accKey s percProg) cpi (poolWithdrawOp k) (poolCashOff k) →
       0 < (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots)).toNat →
       WithdrawConsumeBody s s' receipt ix) := by
  obtain ⟨lo, hi, link, handler⟩ := txFacts hs
  obtain ⟨n, pool, receipt, owner, dex, mkt, destTok, mint, vaultPda, tokProg, percProg, ix, progId, hp,
    c0, c1, c2, c3, c4, c5, c6, c7, c8, ref⟩ := compiled_withdraw_consumes_pending lo hi hK h
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hp, c0, c1, c2, c3, c4, c5, c6, c7, c8,
    fun own len magic layout core => ref own len magic layout link (handler ▸ core)⟩
/-- Issue #201, `Withdraw`: the run itself makes the market caller-writable whenever the payout is positive. -/
theorem tx_withdraw_mktCallerWritable {k : UInt8} {s' : SvmState} (hB : AgaveTxBounds c metas signers txIx)
    (hK : peekPoolKind ACC_MEM_LO txS = .ok k txS) (h : InsuranceModule.handleWithdraw ACC_MEM_LO txS = .ok () s') :
    type_of% (withdrawWritable hB rfl (runOfPoolKind hK h)) := withdrawWritable hB rfl (runOfPoolKind hK h)
theorem tx_withdraw_timer_gate {k : UInt8} {s' : SvmState}
    (hK : peekPoolKind ACC_MEM_LO txS = .ok k txS) (h : InsuranceModule.handleWithdraw ACC_MEM_LO txS = .ok () s') :
    type_of% (compiled_withdraw_timer_gate (txFacts rfl).1 (txFacts rfl).2.1 hK h) :=
  compiled_withdraw_timer_gate (txFacts rfl).1 (txFacts rfl).2.1 hK h
theorem tx_insWithdraw_refines_gen {k : UInt8} {s' : SvmState} (hB : AgaveTxBounds c metas signers txIx)
    (hK : peekPoolKind ACC_MEM_LO txS = .ok k txS) (h : InsuranceModule.handleWithdraw ACC_MEM_LO txS = .ok () s') :
    type_of% (txWithdrawalRun hB rfl rfl rfl rfl rfl hK h).1 := (txWithdrawalRun hB rfl rfl rfl rfl rfl hK h).1
theorem tx_withdraw_consumes_pending {k : UInt8} {s' : SvmState}
    (hK : peekPoolKind ACC_MEM_LO txS = .ok k txS) (h : InsuranceModule.handleWithdraw ACC_MEM_LO txS = .ok () s') :
    type_of% (txConsumeRun rfl hK h) := txConsumeRun rfl hK h
theorem tx_withdraw_exact_payout {k : UInt8} {s' : SvmState} (hB : AgaveTxBounds c metas signers txIx)
    (hK : peekPoolKind ACC_MEM_LO txS = .ok k txS) (h : InsuranceModule.handleWithdraw ACC_MEM_LO txS = .ok () s') :
    type_of% (txWithdrawalRun hB rfl rfl rfl rfl rfl hK h).2 := (txWithdrawalRun hB rfl rfl rfl rfl rfl hK h).2
theorem tx_insWithdraw_refines_insPoolStep {s' : SvmState} (hB : AgaveTxBounds c metas signers txIx)
    (hK : peekPoolKind ACC_MEM_LO txS = .ok 0 txS) (h : InsuranceModule.handleWithdraw ACC_MEM_LO txS = .ok () s') :
    type_of% (txWithdrawalRun (contract := CoreInsWithdrawCpiContract) hB rfl poolCashOff_zero.symm
      poolWithdrawOp_zero.symm poolTag_zero.symm rfl hK h).1 :=
  (txWithdrawalRun hB rfl poolCashOff_zero.symm poolWithdrawOp_zero.symm poolTag_zero.symm rfl hK h).1
theorem tx_buffer_pool_withdraw_cpi_op25 {s' : SvmState} (hB : AgaveTxBounds c metas signers txIx)
    (hK : peekPoolKind ACC_MEM_LO txS = .ok 1 txS) (h : InsuranceModule.handleWithdraw ACC_MEM_LO txS = .ok () s') :
    (type_of% (txWithdrawalRun (contract := CoreBufWithdrawCpiContract) hB rfl poolCashOff_one.symm
      poolWithdrawOp_one.symm poolTag_one.symm rfl hK h).1) ∧ TAG_BUF_POOL ≠ TAG_INS_POOL ∧
      (type_of% (tx_withdraw_timer_gate hK h)) :=
  ⟨(txWithdrawalRun hB rfl poolCashOff_one.symm poolWithdrawOp_one.symm poolTag_one.symm rfl hK h).1, by decide,
    tx_withdraw_timer_gate hK h⟩
end Percolator.Verify.PromiseInsuranceTxSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseInsuranceTxSpecs."
