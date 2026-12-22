import Percolator.Reward.Proofs.RewardCrossUtil

/-!
# Percolator.Reward.Proofs.RewardCrossExec

Forward execution of REAL compiled `RewardModule.dispatch` Op 1 (`StartEpoch`) in linked
`.committed` mode:
1. `startEpoch_linked_prefix`: steps `dispatch` + `handleStartEpoch` guards down to
   `startEpochPullAndTail` on `{ serializeTxWithCpi ... with linkedCalleeProgs := [corePid] }`.
2. `startEpoch_pull_tail_linked`: builds the 56B `accs7` stack array, steps `cpiClaimReward`
   via `cpiClaimReward_fwd`, computes `postQ - preQ = avail`, and steps `startEpochTail` via
   `startEpochTail_active_ok`.
-/
namespace Percolator.Reward.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.CheckedDispatch (bind_ok)
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator Percolator.RewardModule Percolator.Reward.Audit
open Percolator.Reward.CrossAudit Percolator.Core Percolator.Core.Audit Percolator.Core.Impl
open Percolator.Verify.TypedRewardModuleSpecs

theorem startEpoch_linked_prefix {c : Chain} {rewPid corePid cfgKey epKey dex mkt rewAuth
    qMint dexVault qVault : Pubkey} {cfg0 ep0 dex0 mkt0 dv0 qv0 : ChainAcct}
    {s0 : SvmState}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid)
      [] startEpochIx rewPid)
    (hPre : FeeFundedStartPreReady c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0)
    (hMemEq : S.slots.sPre.mem = s0.mem) :
    Percolator.RewardModule.dispatch ACC_MEM_LO s0 =
      startEpochPullAndTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2)
        (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
        (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) s0 := by
  let ms := startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid
  obtain ⟨_, hLkCfg, hLkEp, _, _, _, hLkQv, hCfgOwn, hCfgSz, hCfgMag, hCfgProg, hCfgDex, hCfgMkt,
    hCfgMint, hCfgQv, _, hAct0, _, _, _, _, _, hEpOwn, hEpSz, hEpMag, _, _, _, _, _, _, _, _, _, _,
    _, hMintOwn, _, _, _, _, hQvOwn, hQvSz, _, hQvAuth, _, _, _, _⟩ := hPre
  have hLen10 : (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId corePid).length = 10 := rfl
  have hRd8Eq (p : Ptr) : s0.readU8 p = S.slots.sPre.readU8 p := by
    change s0.mem p = S.slots.sPre.mem p
    rw [← hMemEq]
  have hRd32Eq (p : Ptr) : s0.readU32 p = S.slots.sPre.readU32 p := by
    change memReadU32 s0.mem p = memReadU32 S.slots.sPre.mem p
    rw [← hMemEq]
  have hRd64Eq (p : Ptr) : s0.readU64 p = S.slots.sPre.readU64 p := by
    change memReadU64 s0.mem p = memReadU64 S.slots.sPre.mem p
    rw [← hMemEq]
  have hRdPkEq (p : Ptr) : readPubkey s0 p = readPubkey S.slots.sPre p := by
    unfold readPubkey
    rw [hRd64Eq, hRd64Eq, hRd64Eq, hRd64Eq]
  have hParse0 : Input.parseIxOnly ACC_MEM_LO s0 =
      .ok (10, S.slots.slotPtr 0, TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) s0 :=
    parseIxOnly_mem_eq hMemEq (TxForward.fwd_parseIxOnly S.slots).run
  have hNc (j : Nat) (hj : j + 1 < 10) :
      AccountView.nextCursor (S.slots.slotPtr j) s0 = .ok (S.slots.slotPtr (j + 1)) s0 :=
    nextCursor_mem_eq hMemEq (TxForward.fwd_nextCursor S.slots (i := j) (by omega)).run
  have hNd (j : Nat) (hj : j < 10) :
      RewardModule.requireNonDup (S.slots.slotPtr j) s0 = .ok () s0 := by
    unfold RewardModule.requireNonDup AccountView.requireNonDup
    have hM : s0.readU8 (S.slots.slotPtr j) = ABI.nonDupMarker :=
      (hRd8Eq _).trans (S.slots.slot_info (S.nonDup ⟨j, by omega⟩)).2.2.1
    rw [bind_ok (rfl : rawLoadU8 (S.slots.slotPtr j) s0 = .ok (s0.readU8 (S.slots.slotPtr j)) s0), hM]
    exact require_succeeds _ _ _ rfl
  have hWr (j : Nat) (hj : j < 10) (hw : metaIsWritable ms (S.slots.key ⟨j, by omega⟩) = true) :
      AccountView.isWritable (S.slots.slotPtr j) s0 = .ok true s0 := by
    have h1 := isWritable_fwd S ⟨j, by omega⟩ hw
    have hR := hRd8Eq (S.slots.slotPtr j + ABI.accIsWritableOffset)
    unfold AccountView.isWritable rawLoadU8 at h1 ⊢
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at h1 ⊢
    rw [hR]
    have hEq := SvmStep.ok.inj h1
    exact congrArg (SvmStep.ok · s0) hEq.1
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkCfg]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = ep0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkEp]
  have hA5 : S.slots.acct ⟨5, by omega⟩ = c.acctOrEmpty qMint := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas]
  have hA7 : S.slots.acct ⟨7, by omega⟩ = qv0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkQv]
  have hK (j : Nat) (hj : j < 10) : readPubkey s0 (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, hj⟩ :=
    (hRdPkEq _).trans (S.facts j hj).key
  have hOwn (j : Nat) (hj : j < 10) :
      readPubkey s0 (ownerPtr (S.slots.slotPtr j)) = (S.slots.acct ⟨j, hj⟩).owner :=
    (hRdPkEq _).trans (S.facts j hj).owner
  have hPid : readPubkey s0 S.slots.progIdPtr = rewPid :=
    (hRdPkEq _).trans (serializeTx_progId_eq c ms [] startEpochIx rewPid S.bounds)
  have hIxLen : (TxBuilderAuto.ixSlice S.slots).len = 1 := rfl
  have hIx0 : s0.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 0) = 1 := by
    have hB : S.slots.sPre.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 0) = byteArrayRead startEpochIx 0 :=
      S.ixByte 0 (by decide)
    have h1 : byteArrayRead startEpochIx 0 = 1 := by decide
    exact (hRd8Eq _).trans (hB.trans h1)
  have hDispEq : Percolator.RewardModule.dispatch ACC_MEM_LO s0 = handleStartEpoch ACC_MEM_LO s0 := by
    unfold Percolator.RewardModule.dispatch
    rw [bind_ok hParse0]
    simp only [hIxLen]
    rw [bind_ok (require_succeeds _ _ _ (by decide)),
      bind_ok (show loadU8 (TxBuilderAuto.ixSlice S.slots).ptr 0 s0 = .ok 1 s0 by
        change SvmStep.ok (s0.readU8 ((TxBuilderAuto.ixSlice S.slots).ptr + 0)) s0 = _
        rw [hIx0])]
    rfl
  rw [hDispEq]
  have hCfgChk : checkRewardCfg (S.slots.slotPtr 0) S.slots.progIdPtr s0 = .ok () s0 := by
    unfold checkRewardCfg
    have hDL0 : AccountView.dataLen (S.slots.slotPtr 0) s0 = .ok RewOff.size s0 := by
      change SvmStep.ok (s0.readU64 (S.slots.slotPtr 0 + ABI.accDataLenOffset)) s0 = _
      rw [hRd64Eq, (S.facts 0 (by omega)).dataLen, hA0, hCfgSz]
      rfl
    have hMag0 : loadU32 (dataPtr (S.slots.slotPtr 0)) RewOff.magic s0 = .ok MAGIC_REWARD s0 := by
      change SvmStep.ok (s0.readU32 (dataPtr (S.slots.slotPtr 0) + 0)) s0 = _
      have h1 := (S.facts 0 (by omega)).readU32 0 (by
        rw [hA0, hCfgSz]
        decide)
      rw [hA0] at h1
      exact congrArg (SvmStep.ok · s0) ((hRd32Eq _).trans (h1.trans hCfgMag))
    rw [bind_ok (pubkeyEq_fwd ((hOwn 0 (by omega)).trans ((hA0 ▸ hCfgOwn).trans hPid.symm))),
      bind_ok (require_succeeds _ _ _ rfl), bind_ok hDL0,
      bind_ok (require_succeeds _ _ _ (beq_self_eq_true _)), bind_ok hMag0]
    exact require_succeeds _ _ _ (beq_self_eq_true _)
  have hDL (j : Nat) (hj : j < 10) :
      AccountView.dataLen (S.slots.slotPtr j) s0 =
        .ok (UInt64.ofNat (S.slots.acct ⟨j, hj⟩).data.size) s0 := by
    change SvmStep.ok (s0.readU64 (S.slots.slotPtr j + ABI.accDataLenOffset)) s0 = _
    rw [hRd64Eq, (S.facts j hj).dataLen]
  have hCfgPk (o : UInt64) (ho : o.toNat + 32 ≤ 408) :
      readPubkey s0 (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadPubkey cfg0.data o.toNat := by
    have h1 := (S.facts 0 (by omega)).readPubkey o (by
      rw [hA0, hCfgSz]
      exact ho)
    rw [hA0] at h1
    exact (hRdPkEq _).trans h1
  unfold handleStartEpoch
  rw [bind_ok hParse0]
  dsimp only
  rw [bind_ok (require_succeeds _ _ _ (by decide)),
    bind_ok (hNc 0 (by omega)), bind_ok (hNc 1 (by omega)), bind_ok (hNc 2 (by omega)),
    bind_ok (hNc 3 (by omega)), bind_ok (hNc 4 (by omega)), bind_ok (hNc 5 (by omega)),
    bind_ok (hNc 6 (by omega)), bind_ok (hNc 7 (by omega)), bind_ok (hNc 8 (by omega))]
  simp only [Nat.reduceAdd]
  rw [bind_ok (hNd 0 (by omega)), bind_ok (hNd 1 (by omega)), bind_ok (hNd 2 (by omega)),
    bind_ok (hNd 3 (by omega)), bind_ok (hNd 4 (by omega)), bind_ok (hNd 5 (by omega)),
    bind_ok (hNd 6 (by omega)), bind_ok (hNd 7 (by omega)), bind_ok (hNd 8 (by omega)),
    bind_ok (hNd 9 (by omega)),
    bind_ok (hWr 0 (by omega) (by
      change metaIsWritable ms cfgKey = true
      simp [metaIsWritable, ms, startEpochMetas])),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (hWr 1 (by omega) (by
      change metaIsWritable ms epKey = true
      simp [metaIsWritable, ms, startEpochMetas])),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok hCfgChk,
    bind_ok (pubkeyEq_fwd ((hOwn 1 (by omega)).trans ((hA1 ▸ hEpOwn).trans hPid.symm))),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (hDL 1 (by omega)),
    bind_ok (require_succeeds _ _ _ (by
      rw [hA1, hEpSz]
      rfl)),
    bind_ok (show loadU32 (dataPtr (S.slots.slotPtr 1)) 0 s0 = .ok 0 s0 by
      change SvmStep.ok (s0.readU32 (dataPtr (S.slots.slotPtr 1) + 0)) s0 = _
      have h1 := (S.facts 1 (by omega)).readU32 0 (by
        rw [hA1, hEpSz]
        decide)
      rw [hA1] at h1
      exact congrArg (SvmStep.ok · s0) ((hRd32Eq _).trans (h1.trans hEpMag))),
    bind_ok (require_succeeds _ _ _ (by decide)),
    bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.activeQuote s0 = .ok 0 s0 by
      change SvmStep.ok (s0.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.activeQuote)) s0 = _
      have h1 := (S.facts 0 (by omega)).readU64 RewOff.activeQuote (by
        rw [hA0, hCfgSz]
        decide)
      rw [hA0] at h1
      exact congrArg (SvmStep.ok · s0) ((hRd64Eq _).trans (h1.trans hAct0))),
    bind_ok (require_succeeds _ _ _ (by decide)),
    bind_ok (pubkeyEq_fwd ((hK 9 (by omega)).trans ((hCfgPk RewOff.percProg (by decide)).trans hCfgProg).symm)),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (pubkeyEq_fwd ((hK 2 (by omega)).trans ((hCfgPk RewOff.dex (by decide)).trans hCfgDex).symm)),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (pubkeyEq_fwd ((hK 3 (by omega)).trans ((hCfgPk RewOff.market (by decide)).trans hCfgMkt).symm)),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (pubkeyEq_fwd ((hK 5 (by omega)).trans ((hCfgPk RewOff.quoteMint (by decide)).trans hCfgMint).symm)),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (pubkeyEq_fwd ((hK 7 (by omega)).trans ((hCfgPk RewOff.quoteVault (by decide)).trans hCfgQv).symm)),
    bind_ok (require_succeeds _ _ _ rfl),
    bind_ok (checkTokenOr2022Prog_spl_fwd (hK 8 (by omega))),
    bind_ok (requireKeyEq_fwd ((hOwn 5 (by omega)).trans ((hA5 ▸ hMintOwn).trans (hK 8 (by omega)).symm))),
    bind_ok (requireKeyEq_fwd ((hOwn 7 (by omega)).trans ((hA7 ▸ hQvOwn).trans (hK 8 (by omega)).symm))),
    bind_ok (hDL 7 (by omega)),
    bind_ok (require_succeeds _ _ _ (by
      rw [hA7, hQvSz]
      decide)),
    bind_ok (pubkeyEq_fwd (by
      have h1 := (S.facts 7 (by omega)).readPubkey 32 (by
        rw [hA7, hQvSz]
        decide)
      rw [hA7] at h1
      exact (hRdPkEq _).trans (h1.trans (hQvAuth.trans (hK 4 (by omega)).symm)))),
    bind_ok (require_succeeds _ _ _ rfl)]

theorem startEpoch_pull_tail_linked {c : Chain} {rewPid corePid cfgKey epKey dex mkt
    rewAuth qMint dexVault qVault : Pubkey} {cfg0 ep0 dex0 mkt0 dv0 qv0 : ChainAcct}
    {cpi : VerifyCpiHandler} {s0 : SvmState}
    (S : LocalTxSetup c
      (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault splTokenProgId corePid)
      [] startEpochIx rewPid)
    (hPre : FeeFundedStartPreReady c rewPid corePid cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      cfg0 ep0 dex0 mkt0 dv0 qv0)
    (hCoreCpi : CoreClaimRewardCpi c cpi rewPid corePid dex mkt rewAuth qMint dexVault qVault
      (Market.readBytes mkt0.data).rewardAccrued)
    (hMem0 : s0.mem = S.slots.sPre.mem)
    (hSp0 : s0.stackSp = STACK_MEM_HI)
    (hCpi0 : s0.cpiHandler = cpi)
    (hLink0 : s0.linkedCalleeProgs = [pubkeyToBytes corePid])
    (hBase0 : s0.cpiBaselineMem = none)
    (hAlloc0 : s0.txDataAllocated = 0)
    (hCaller0 : s0.callerProgramId = pubkeyToBytes rewPid)
    (hPriv0 : s0.callerSlotPrivileges = S.slots.sPre.callerSlotPrivileges)
    (hOrig0 : s0.callerSlotOrigDataLens = S.slots.sPre.callerSlotOrigDataLens)
    (hSlot0 : s0.slot = c.slot) :
    let avail := (Market.readBytes mkt0.data).rewardAccrued
    ∃ sFinal sPostCpi prop,
      startEpochPullAndTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2)
        (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
        (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) s0 = .ok () sFinal ∧
      startEpochTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) false avail sPostCpi = .ok () sFinal ∧
      (∀ a, sPostCpi.mem a = prop a) ∧
      (∀ x,
        ¬ inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 3)) MktOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 6)) 165 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 7)) 165 x →
        STACK_MEM_HI.toNat ≤ x.toNat →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) - avail ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) - avail ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 2)) DexOff.size x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 2) + DexOff.vaultBalance) 8 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 2) + DexOff.totalRewards) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) - avail ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 6) + 64) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 6) + 64) - avail ∧
      (∀ x, inSpan (dataPtr (S.slots.slotPtr 7)) 165 x →
        ¬ inSpan (dataPtr (S.slots.slotPtr 7) + 64) 8 x →
        prop x = S.slots.sPre.mem x) ∧
      memReadU64 prop (dataPtr (S.slots.slotPtr 7) + 64) =
        S.slots.sPre.readU64 (dataPtr (S.slots.slotPtr 7) + 64) + avail ∧
      StackRoom sPostCpi 64 ∧ sPostCpi.stackSp.toNat % 8 = 0 ∧ sPostCpi.slot = c.slot := by
  intro avail
  have hPre' := hPre
  obtain ⟨_, hLkCfg, hLkEp, hLkDex, hLkMkt, hLkDv, hLkQv, _, hCfgSz, _, _, _, _, _, _, hCfgMktId,
    _, hMin1, hRLo, hRHi, hEpNw, hSlotNw, _, hEpSz, _, _, hDexSz, _, hMktOwn, hMktSz, _,
    hMktMag, hMktDex, hMktRec, hMktStat, hAvailPos, _, _, _, hDvSz, _, _, hQvSz, _, _,
    hQvNw, hRollNw, hGeMin, _⟩ := hPre
  have hLen10 : (startEpochMetas cfgKey epKey dex mkt rewAuth qMint dexVault qVault
      splTokenProgId corePid).length = 10 := rfl
  have hRd8Eq (p : Ptr) : s0.readU8 p = S.slots.sPre.readU8 p := by
    change s0.mem p = S.slots.sPre.mem p
    rw [hMem0]
  have hRd32Eq (p : Ptr) : s0.readU32 p = S.slots.sPre.readU32 p := by
    change memReadU32 s0.mem p = memReadU32 S.slots.sPre.mem p
    rw [hMem0]
  have hRd64Eq (p : Ptr) : s0.readU64 p = S.slots.sPre.readU64 p := by
    change memReadU64 s0.mem p = memReadU64 S.slots.sPre.mem p
    rw [hMem0]
  have hRdPkEq (p : Ptr) : readPubkey s0 p = readPubkey S.slots.sPre p := by
    unfold readPubkey
    rw [hRd64Eq, hRd64Eq, hRd64Eq, hRd64Eq]
  have hA0 : S.slots.acct ⟨0, by omega⟩ = cfg0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkCfg]
  have hA1 : S.slots.acct ⟨1, by omega⟩ = ep0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkEp]
  have hA2 : S.slots.acct ⟨2, by omega⟩ = dex0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkDex]
  have hA3 : S.slots.acct ⟨3, by omega⟩ = mkt0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkMkt]
  have hA6 : S.slots.acct ⟨6, by omega⟩ = dv0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkDv]
  have hA7 : S.slots.acct ⟨7, by omega⟩ = qv0 := by
    simp [TxSlotBundle.acct, TxSlotBundle.key, TxSlotBundle.accMeta, startEpochMetas,
      Chain.acctOrEmpty, hLkQv]
  have hK (j : Nat) (hj : j < 10) : readPubkey s0 (keyPtr (S.slots.slotPtr j)) = S.slots.key ⟨j, hj⟩ :=
    (hRdPkEq _).trans (S.facts j hj).key
  have hOwn3 : readPubkey s0 (ownerPtr (S.slots.slotPtr 3)) = corePid :=
    (hRdPkEq _).trans (((S.facts 3 (by omega)).owner).trans (hA3 ▸ hMktOwn))
  have hDL3 : AccountView.dataLen (S.slots.slotPtr 3) s0 = .ok MktOff.size s0 := by
    change SvmStep.ok (s0.readU64 (S.slots.slotPtr 3 + ABI.accDataLenOffset)) s0 = _
    rw [hRd64Eq, (S.facts 3 (by omega)).dataLen, hA3, hMktSz]
    rfl
  have hMktMagRd : s0.readU32 (dataPtr (S.slots.slotPtr 3) + MktOff.magic) = MAGIC_MARKET := by
    have h1 := (S.facts 3 (by omega)).readU32 MktOff.magic (by
      rw [hA3, hMktSz]
      decide)
    rw [hA3] at h1
    exact (hRd32Eq _).trans (h1.trans hMktMag)
  have hMktDexRd : readPubkey s0 (dataPtr (S.slots.slotPtr 3) + MktOff.dex) = dex := by
    have h1 := (S.facts 3 (by omega)).readPubkey MktOff.dex (by
      rw [hA3, hMktSz]
      decide)
    rw [hA3] at h1
    exact (hRdPkEq _).trans (h1.trans hMktDex)
  have hMktIdRd : s0.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.marketId) =
      (Market.readBytes mkt0.data).marketId := by
    have h1 := (S.facts 3 (by omega)).readU64 MktOff.marketId (by
      rw [hA3, hMktSz]
      decide)
    rw [hA3] at h1
    exact (hRd64Eq _).trans h1
  have hCfgIdRd : s0.readU64 (dataPtr (S.slots.slotPtr 0) + RewOff.marketId) =
      (Market.readBytes mkt0.data).marketId := by
    have h1 := (S.facts 0 (by omega)).readU64 RewOff.marketId (by
      rw [hA0, hCfgSz]
      decide)
    rw [hA0] at h1
    exact (hRd64Eq _).trans (h1.trans hCfgMktId)
  have hMktRecRd : readPubkey s0 (dataPtr (S.slots.slotPtr 3) + MktOff.rewardRecipient) = rewAuth := by
    have h1 := (S.facts 3 (by omega)).readPubkey MktOff.rewardRecipient (by
      rw [hA3, hMktSz]
      decide)
    rw [hA3] at h1
    exact (hRdPkEq _).trans (h1.trans hMktRec)
  have hMktAvailRd : s0.readU64 (dataPtr (S.slots.slotPtr 3) + MktOff.rewardAccrued) = avail := by
    have h1 := (S.facts 3 (by omega)).readU64 MktOff.rewardAccrued (by
      rw [hA3, hMktSz]
      decide)
    rw [hA3] at h1
    exact (hRd64Eq _).trans h1
  have hMktStatRd : s0.readU8 (dataPtr (S.slots.slotPtr 3) + MktOff.status) = STATUS_ACTIVE := by
    have h1 := (S.facts 3 (by omega)).readU8 MktOff.status (by
      rw [hA3, hMktSz]
      decide)
    rw [hA3] at h1
    exact (hRd8Eq _).trans (h1.trans hMktStat)
  have hPreQRd : s0.readU64 (dataPtr (S.slots.slotPtr 7) + 64) = qv0.splAmount := by
    have h1 := (S.facts 7 (by omega)).readU64 64 (by
      rw [hA7, hQvSz]
      decide)
    rw [hA7] at h1
    exact (hRd64Eq _).trans h1
  obtain ⟨a7, sA7, hA7Run, hA7Rd0, hA7Rd1, hA7Rd2, hA7Rd3, hA7Rd4, hA7Rd5, hA7Rd6, hA7Above,
    hA7Sp, hA7Cpi, hA7Link, hA7Base, hA7Alloc, hA7Caller, hA7Priv, hA7Orig, hA7Slot⟩ :=
    store_accs7_spec (S.slots.slotPtr 2) (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 5)
      (S.slots.slotPtr 6) (S.slots.slotPtr 7) (S.slots.slotPtr 8) s0 hSp0
  have hA7AbovePre : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → sA7.mem x = S.slots.sPre.mem x :=
    fun x hx => (hA7Above x hx).trans (congrFun hMem0 x)
  have hStLo : 1024 ≤ STACK_MEM_HI.toNat := by decide
  have hStAl : STACK_MEM_HI.toNat % 8 = 0 := by decide
  have hA7SpN : sA7.stackSp.toNat = STACK_MEM_HI.toNat - 56 := by
    rw [hA7Sp]
    decide
  have hBumpRd : sA7.readU8 (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump) = rewPdaBump cfg0.data := by
    have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
    dsimp only at hI0
    have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hB0 : (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump).toNat =
        (dataPtr (S.slots.slotPtr 0)).toNat + RewOff.pdaBump.toNat :=
      u64_add_toNat_noWrap (by
        rw [hA0, hCfgSz] at hI0
        have : RewOff.pdaBump.toNat = 4 := rfl
        have : RewOff.size.toNat = 408 := rfl
        omega)
    change sA7.mem (dataPtr (S.slots.slotPtr 0) + RewOff.pdaBump) = _
    rw [hA7AbovePre _ (by omega)]
    have h1 := (S.facts 0 (by omega)).readU8 RewOff.pdaBump (by
      rw [hA0, hCfgSz]
      decide)
    rw [hA0] at h1
    exact h1
  obtain ⟨sPostCpi, prop, hCpiOk, hMemProp, hOutProp, hDexOut, hDexVb, hDexTr, _, hMktRew, _, hDvSpl,
    hQvOut, hQvSpl, hSpPost, hSlotPost⟩ :=
    cpiClaimReward_fwd (s := sA7) S hPre' hCoreCpi hA7Rd0 hA7Rd1 hA7Rd2 hA7Rd3 hA7Rd4 hA7Rd5 hA7Rd6
      ⟨by omega, by omega⟩ hA7AbovePre (hA7Cpi.trans hCpi0) (hA7Link.trans hLink0)
      (hA7Base.trans hBase0) (hA7Alloc.trans hAlloc0) (hA7Caller.trans hCaller0)
      (hA7Priv.trans hPriv0) (hA7Orig.trans hOrig0) (hA7Slot.trans hSlot0)
  have hPostQ : sPostCpi.readU64 (dataPtr (S.slots.slotPtr 7) + 64) = qv0.splAmount + avail := by
    have hEq : sPostCpi.readU64 (dataPtr (S.slots.slotPtr 7) + 64) =
        memReadU64 prop (dataPtr (S.slots.slotPtr 7) + 64) := by
      change memReadU64 sPostCpi.mem _ = memReadU64 prop _
      rw [funext hMemProp]
    rw [hEq, hQvSpl, ← hRd64Eq, hPreQRd]
  have hSubOk : checkedSub64 (qv0.splAmount + avail) qv0.splAmount Err.arithmeticOverflow sPostCpi =
      .ok avail sPostCpi := by
    have hLe : qv0.splAmount ≤ qv0.splAmount + avail := UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap hQvNw]
      omega)
    have hEq : qv0.splAmount + avail - qv0.splAmount = avail := UInt64.toNat_inj.mp (by
      rw [UInt64.toNat_sub_of_le _ _ hLe, u64_add_toNat_noWrap hQvNw]
      dsimp only [avail]
      omega)
    unfold checkedSub64
    rw [bind_ok (require_succeeds _ _ _ (by simp [hLe])), hEq]
    rfl
  have hSlotDisj (i j : Nat) (hi : i < 10) (hj : j < 10) (hne : i ≠ j) :
      ∀ x, inSpan (dataPtr (S.slots.slotPtr i)) (UInt64.ofNat (S.slots.acct ⟨i, by omega⟩).data.size) x →
        ¬ inSpan (dataPtr (S.slots.slotPtr j)) (UInt64.ofNat (S.slots.acct ⟨j, by omega⟩).data.size) x := by
    have hIi := S.slots.slot_info (S.nonDup ⟨i, by omega⟩)
    have hIj := S.slots.slot_info (S.nonDup ⟨j, by omega⟩)
    dsimp only at hIi hIj
    have hDi : (dataPtr (S.slots.slotPtr i)).toNat = (S.slots.slotPtr i).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hDj : (dataPtr (S.slots.slotPtr j)).toNat = (S.slots.slotPtr j).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    intro x hxi hxj
    unfold inSpan at hxi hxj
    have hLi : (UInt64.ofNat (S.slots.acct ⟨i, by omega⟩).data.size).toNat =
        (S.slots.acct ⟨i, by omega⟩).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hLj : (UInt64.ofNat (S.slots.acct ⟨j, by omega⟩).data.size).toNat =
        (S.slots.acct ⟨j, by omega⟩).data.size := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact slot_inSlotFull_disjoint S (i := i) (j := j) (x := x) (by omega) (by omega) hne
      (by
        unfold inSlotFull inSpanNat
        omega)
      (by
        unfold inSlotFull inSpanNat
        omega)
  have hCfgDataEq : ∀ x, inSpan (dataPtr (S.slots.slotPtr 0)) 408 x →
      sPostCpi.mem x = S.slots.sPre.mem x := fun x hx => by
    have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
    dsimp only at hI0
    have hStAcc : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hx0 : inSpan (dataPtr (S.slots.slotPtr 0)) (UInt64.ofNat (S.slots.acct ⟨0, by omega⟩).data.size) x := by
      rw [hA0, hCfgSz]
      exact hx
    rw [hMemProp x]
    exact hOutProp x
      (fun h => hSlotDisj 0 2 (by omega) (by omega) (by decide) x hx0 (by
        rw [hA2, hDexSz]
        exact h))
      (fun h => hSlotDisj 0 3 (by omega) (by omega) (by decide) x hx0 (by
        rw [hA3, hMktSz]
        exact h))
      (fun h => hSlotDisj 0 6 (by omega) (by omega) (by decide) x hx0 (by
        rw [hA6, hDvSz]
        exact h))
      (fun h => hSlotDisj 0 7 (by omega) (by omega) (by decide) x hx0 (by
        rw [hA7, hQvSz]
        exact h))
      (by
        unfold inSpan at hx
        omega)
  have hCfgPost64 (o : UInt64) (ho : o.toNat + 8 ≤ 408) :
      sPostCpi.readU64 (dataPtr (S.slots.slotPtr 0) + o) = byteArrayReadU64 cfg0.data o.toNat := by
    have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
    dsimp only at hI0
    have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
      u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
    have hO0 : (dataPtr (S.slots.slotPtr 0) + o).toNat = (dataPtr (S.slots.slotPtr 0)).toNat + o.toNat :=
      u64_add_toNat_noWrap (by
        rw [hA0, hCfgSz] at hI0
        have : RewOff.size.toNat = 408 := rfl
        omega)
    have hEq := readU64_eq_of_memEqRange (s1 := sPostCpi) (s2 := S.slots.sPre)
      (a := dataPtr (S.slots.slotPtr 0) + o) (by
        rw [hA0, hCfgSz] at hI0
        have : RewOff.size.toNat = 408 := rfl
        omega) fun x hx => hCfgDataEq x (by
      unfold inSpan at hx ⊢
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have h408 : (408 : UInt64).toNat = 408 := rfl
      omega)
    rw [hEq]
    have h1 := (S.facts 0 (by omega)).readU64 o (by
      rw [hA0, hCfgSz]
      exact ho)
    rw [hA0] at h1
    exact h1
  have hSpPostNat : sPostCpi.stackSp.toNat = STACK_MEM_HI.toNat - 688 := by
    rw [hSpPost, hA7Sp]
    decide
  have hRoom64 : StackRoom sPostCpi 64 := ⟨by omega, by omega⟩
  have hAlPost : sPostCpi.stackSp.toNat % 8 = 0 := by omega
  have hI0 := S.slots.slot_info (S.nonDup ⟨0, by omega⟩)
  have hI1 := S.slots.slot_info (S.nonDup ⟨1, by omega⟩)
  dsimp only at hI0 hI1
  rw [hA0, hCfgSz] at hI0
  rw [hA1, hEpSz] at hI1
  have hD0 : (dataPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hD1 : (dataPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hK0N : (keyPtr (S.slots.slotPtr 0)).toNat = (S.slots.slotPtr 0).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hK1N : (keyPtr (S.slots.slotPtr 1)).toNat = (S.slots.slotPtr 1).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have h01Order : (S.slots.slotPtr 0).toNat + 88 + 408 ≤ (S.slots.slotPtr 1).toNat ∨
      (S.slots.slotPtr 1).toNat + 88 + 112 ≤ (S.slots.slotPtr 0).toNat := by
    have hD01 : ∀ x, inSlotFull (S.slots.slotPtr 0) 408 x → inSlotFull (S.slots.slotPtr 1) 112 x → False :=
      fun x h0 h1 => slot_inSlotFull_disjoint S (i := 0) (j := 1) (by omega) (by omega) (by decide)
        (by
          rw [hA0, hCfgSz]
          exact h0)
        (by
          rw [hA1, hEpSz]
          exact h1)
    by_cases hLt : (S.slots.slotPtr 0).toNat ≤ (S.slots.slotPtr 1).toNat
    · left
      exact Classical.byContradiction fun hGt =>
        hD01 (S.slots.slotPtr 1)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            omega)
    · right
      exact Classical.byContradiction fun hGt =>
        hD01 (S.slots.slotPtr 0)
          (by
            unfold inSlotFull inSpanNat
            omega)
          (by
            unfold inSlotFull inSpanNat
            omega)
  have hFrame : StartEpochFrame (S.slots.slotPtr 0) (S.slots.slotPtr 1) sPostCpi :=
    { hSp := hRoom64.mono (by decide)
      hAlign := hAlPost
      hAccC := by omega
      hAccE := by omega
      hC := by
        have : RewOff.size.toNat = 408 := rfl
        omega
      hE := by
        have : EpochOff.size.toNat = 112 := rfl
        omega
      hKC := by omega
      hKE := by omega
      hDisj := by
        unfold spansDisjoint
        have : (408 : UInt64).toNat = 408 := rfl
        have : (112 : UInt64).toNat = 112 := rfl
        omega
      hKDC := by
        unfold spansDisjoint
        have : (408 : UInt64).toNat = 408 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        omega
      hKDE := by
        unfold spansDisjoint
        have : (112 : UInt64).toNat = 112 := rfl
        have : (32 : UInt64).toNat = 32 := rfl
        omega
      hEpNW := by
        rw [hCfgPost64 RewOff.activeEpochId (by decide)]
        exact hEpNw
      hSlotNW := by
        rw [hSlotPost, hCfgPost64 RewOff.epochSlots (by decide)]
        exact hSlotNw }
  obtain ⟨sFinal, hTailOk⟩ := startEpochTail_active_ok (S.slots.slotPtr 0) (S.slots.slotPtr 1)
    avail sPostCpi hFrame
    (by
      rw [hCfgPost64 RewOff.rolloverQuote (by decide)]
      exact hRollNw)
    (by
      rw [hCfgPost64 RewOff.minBatchQuote (by decide)]
      exact hMin1)
    (by
      rw [hCfgPost64 RewOff.minBatchQuote (by decide), hCfgPost64 RewOff.rolloverQuote (by decide)]
      exact hGeMin)
    (by
      rw [hCfgPost64 RewOff.reserveRateE6 (by decide)]
      exact hRLo)
    (by
      rw [hCfgPost64 RewOff.reserveRateE6 (by decide)]
      exact hRHi)
  have hPullRun : startEpochPullAndTail (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2)
      (S.slots.slotPtr 3) (S.slots.slotPtr 4) (S.slots.slotPtr 5) (S.slots.slotPtr 6)
      (S.slots.slotPtr 7) (S.slots.slotPtr 8) (S.slots.slotPtr 9) s0 = .ok () sFinal := by
    unfold startEpochPullAndTail
    have hLiveOwn : pubkeyEq (ownerPtr (S.slots.slotPtr 3)) (keyPtr (S.slots.slotPtr 9)) s0 = .ok true s0 :=
      pubkeyEq_fwd (hOwn3.trans (hK 9 (by omega)).symm)
    have hStatNe : (STATUS_ACTIVE == STATUS_RESOLVED) = false := by decide
    rw [bind_ok hLiveOwn]
    simp only [Bool.true_and]
    rw [bind_ok hDL3]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [bind_ok (show loadU32 (dataPtr (S.slots.slotPtr 3)) MktOff.magic s0 = .ok MAGIC_MARKET s0 from
          congrArg (SvmStep.ok · s0) hMktMagRd),
      bind_ok (pubkeyEq_fwd (hMktDexRd.trans (hK 2 (by omega)).symm)),
      bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 3)) MktOff.marketId s0 = .ok _ s0 from
        congrArg (SvmStep.ok · s0) hMktIdRd),
      bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 0)) RewOff.marketId s0 = .ok _ s0 from
        congrArg (SvmStep.ok · s0) hCfgIdRd),
      bind_ok (pubkeyEq_fwd (hMktRecRd.trans (hK 4 (by omega)).symm))]
    simp only [beq_self_eq_true, Bool.and_true]
    rw [bind_ok (show (pure true : SolanaM Bool) s0 = .ok true s0 from rfl)]
    simp only [↓reduceIte]
    rw [bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 3)) MktOff.rewardAccrued s0 = .ok avail s0 from
          congrArg (SvmStep.ok · s0) hMktAvailRd),
      bind_ok (show loadU8 (dataPtr (S.slots.slotPtr 3)) MktOff.status s0 = .ok STATUS_ACTIVE s0 from
        congrArg (SvmStep.ok · s0) hMktStatRd)]
    simp only [Bool.not_true, hStatNe, Bool.false_or]
    rw [ite_eq_left hAvailPos]
    rw [bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 7)) 64 s0 = .ok qv0.splAmount s0 from
          congrArg (SvmStep.ok · s0) hPreQRd)]
    refine (hA7Run _).trans ?_
    rw [bind_ok (show loadU8 (dataPtr (S.slots.slotPtr 0)) RewOff.pdaBump sA7 = .ok (rewPdaBump cfg0.data) sA7 from
        congrArg (SvmStep.ok · sA7) hBumpRd),
      bind_ok hCpiOk,
      bind_ok (show loadU64 (dataPtr (S.slots.slotPtr 7)) 64 sPostCpi = .ok (qv0.splAmount + avail) sPostCpi from
        congrArg (SvmStep.ok · sPostCpi) hPostQ),
      bind_ok hSubOk]
    exact hTailOk
  exact ⟨sFinal, sPostCpi, prop, hPullRun, hTailOk, hMemProp, hOutProp, hDexVb, hDexTr, hDexOut, hMktRew,
    hDvSpl, hQvOut, hQvSpl, hRoom64, hAlPost, hSlotPost⟩

end Percolator.Reward.Proofs
