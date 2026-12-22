import Percolator.Verify.CoreGenesisLedgerTrace
import Percolator.Core.Proofs.LedgerNVHelpers
import Percolator.Verify.CreateMarketDslSpec

/-!
# Concrete Multi-Step Genesis Witnesses on `CorePostGenesisTrace` (`percolator-lean#229`, `#247`)

Instantiates `coreGenesisTrace_safety` and `CorePostGenesisTrace.safety_nonNative` end-to-end on
`concreteTypedWorld` over REAL compiled `Percolator.Core.dispatch`.
-/

set_option autoImplicit false

namespace Percolator.Verify.CoreGenesisTraceWitnessBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.TxForward LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.HandlerContract LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslEvent
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ExitViewAuto
open Percolator Percolator.TypedAccounts Percolator.Core Percolator.Core.Impl
open Percolator.Core.Audit Percolator.Core.Proofs Percolator.Core.Abi
open Percolator.Core.SimpleOps Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.AbstractSimpleSpecs (zeroDex)
open Percolator.Verify.PromiseCoreWaveHandlers (slotKey TokenOp DirectOp)
open Percolator.Verify.PromiseCoreCompiledBridge
open Percolator.Verify.LedgerTraceNonNative
open Percolator.Verify.CoreGenesisLedgerTrace
open Percolator.Verify.PromiseCoreFlatWithdrawFwd (FlatReady op7_flat_withdraw_exists)
open Percolator.Verify.PromiseCoreWindDownCranksFwd (witPolicy)

/-! ## 1. Pre-Genesis Chain (`gwC0`) & Reuse of `nvStep0_ok_state` -/

private def gwAccts0 : List ChainAcct := nvAccts0 ++ [freshMktAcct]
def gwC0 : Chain := WitnessAuto.mkChain 1 gwAccts0
abbrev gwMsCm : List TxAccMeta :=
  createMarketMetas abiDexKey abiWMktKey abiWMintKey abiWOwnerKey

private theorem gwC0_accts_mem {k : Pubkey} {a : ChainAcct} (ha : gwC0.accts k = some a) :
    a ∈ gwAccts0 ∧ a.key = k := by
  have hf : gwAccts0.find? (fun x => x.key == k) = some a := ha
  exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

private theorem gwC0_acct_eq_nvC0 :
    gwC0.accts abiDexKey = nvC0.accts abiDexKey ∧
    gwC0.accts abiWOwnerKey = nvC0.accts abiWOwnerKey ∧
    gwC0.accts abiWMintKey = nvC0.accts abiWMintKey ∧
    gwC0.accts abiVaultKey = nvC0.accts abiVaultKey ∧
    gwC0.accts splTokenProgId = nvC0.accts splTokenProgId ∧
    gwC0.accts systemProgId = nvC0.accts systemProgId :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem txAccSpecsAux_congr {c1 c2 : Chain} {allMs : List TxAccMeta}
    {sg seen : List Pubkey} :
    ∀ ms : List TxAccMeta, (∀ m ∈ ms, c1.accts m.key = c2.accts m.key) →
      txAccSpecsAux c1 allMs sg seen ms = txAccSpecsAux c2 allMs sg seen ms
  | [], _ => rfl
  | m :: rest, h => by
    unfold txAccSpecsAux
    have hK : c1.acctOrEmpty m.key = c2.acctOrEmpty m.key := by
      unfold Chain.acctOrEmpty
      rw [h m (List.mem_cons_self ..)]
    rw [hK, txAccSpecsAux_congr rest (fun x hx => h x (List.mem_cons_of_mem m hx))]

private theorem gwC0_txAccSpecs_eq_nvC0 :
    txAccSpecs gwC0 nvMs0 [abiWOwnerKey] = txAccSpecs nvC0 nvMs0 [abiWOwnerKey] := by
  unfold txAccSpecs
  refine txAccSpecsAux_congr nvMs0 fun m hm => ?_
  simp only [nvMs0, initDexMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem gwC0_serialize_step0_eq :
    serializeTx gwC0 nvMs0 [abiWOwnerKey] nvIx0 abiVaultPid =
      serializeTx nvC0 nvMs0 [abiWOwnerKey] nvIx0 abiVaultPid := by
  unfold serializeTx serializeMem
  rw [gwC0_txAccSpecs_eq_nvC0]
  rfl

private theorem gwS0 : LocalTxSetup gwC0 nvMs0 [abiWOwnerKey] nvIx0 abiVaultPid := by
  refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide +kernel)
  intro m hm a ha
  simp only [nvMs0, initDexMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Option.some.inj (ha.symm.trans (rfl : gwC0.accts abiDexKey = some nvFreshDex))]
    decide +kernel
  · rw [Option.some.inj (ha.symm.trans (rfl : gwC0.accts abiWOwnerKey = some nvAdminAcct))]
    decide +kernel
  · rw [Option.some.inj (ha.symm.trans (rfl : gwC0.accts abiWMintKey = some abiMintAcct))]
    decide +kernel
  · exact absurd ha (by
      change gwC0.accts abiVaultKey ≠ some a
      rw [gwC0_acct_eq_nvC0.2.2.2.1]
      intro h
      cases h)
  · exact absurd ha (by
      change gwC0.accts splTokenProgId ≠ some a
      rw [gwC0_acct_eq_nvC0.2.2.2.2.1]
      intro h
      cases h)
  · exact absurd ha (by
      change gwC0.accts systemProgId ≠ some a
      rw [gwC0_acct_eq_nvC0.2.2.2.2.2]
      intro h
      cases h)

private theorem gwC0_live : LiveLedger gwC0 := by
  intro k a ha
  obtain ⟨hMem, _⟩ := gwC0_accts_mem ha
  simp only [gwAccts0, nvAccts0, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private theorem gwC0_nonNative : NonNativeSplLedger gwC0 := by
  intro k a ha hNat
  obtain ⟨hMem, _⟩ := gwC0_accts_mem ha
  simp only [gwAccts0, nvAccts0, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hNat.2.1 (by decide +kernel)
  · exact absurd hNat.2.1 (by decide +kernel)
  · exact absurd hNat.2.1 (by decide +kernel)
  · exact absurd hNat.2.1 (by decide +kernel)
  · exact hNat.2.2 (by decide +kernel)
  · exact absurd hNat.2.1 (by decide +kernel)

theorem gwC0_ledgerFunds : LedgerFunds gwC0 :=
  ledgerFunds_of_nonNative gwC0_live gwC0_nonNative

/-! ## 2. Forward Existence of Op 2 (`CreateMarket`) over Any Chain `c` -/

private theorem kGetClockSlot_eq (s : SvmState) (hSp : s.stackSp = STACK_MEM_HI) :
    Kernels.getClockSlot s = LeanSVM.getClockSlot s := by
  unfold Kernels.getClockSlot LeanSVM.getClockSlot stackAlloc rawStackAlloc sysGetClock getClock
  simp only [Bind.bind, SolanaM.bind, SolanaM.require, hSp]
  rfl

private theorem wordStores_pure_ok (p : Ptr) (fs : Contract.Words) (s : SvmState) :
    wordStores p fs (SolanaM.pure ()) s = .ok () (Contract.writeWords p s fs) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    unfold wordStores Contract.writeWords
    exact ih (s.writeU64 (p + f.1) f.2)

private theorem createMarketInit_run_ok (cur : Query.Cursor (Fin 4)) (s wClk : SvmState) (sl : UInt64)
    (hLen : cur.ix.len = 81) (hClk : Kernels.getClockSlot s = .ok sl wClk) :
    ∃ s2, createMarketInitHandler.run Kernels.getClockSlot cur s = .ok () s2 := by
  change ∃ s2, createMarketInitHandler.toUpdateEv.run Kernels.getClockSlot cur s = .ok () s2
  unfold DslEvent.UpdateEv.run
  dsimp only [VerifiedHandlerEv.toUpdateEv, createMarketInitHandler, optArgU64, readKey,
    VerifiedHandler.guardedRead, VerifiedHandler.checkSpecs, VerifiedHandler.checkDistinct,
    Query.arg, Query.word, Query.bind, Query.pure, SolanaM.require, loadU64,
    Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  rw [hLen]
  simp only [show decide ((81 : UInt64) ≥ 81) = true from rfl,
    show ¬ ((81 : UInt64) ≥ 113 + 8) from by decide,
    show ¬ ((81 : UInt64) ≥ 115 + 8) from by decide,
    rawLoadU64, loadPubkeyAt, loadU64, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, ↓reduceIte]
  rw [hClk]
  dsimp only [Scalar.require, SolanaM.require, SolanaM.pure, DeclEvent.silent]
  simp only [show decide ((0 : UInt64) >>> 48 &&& 65535 ≤ BPS_DEN) = true from rfl, ↓reduceIte]
  rw [LeanSVM.Writes.valid]
  exact ⟨_, wordStores_pure_ok _ _ wClk⟩

private theorem gw_createMarket_fwd {c : Chain} {d m : ChainAcct}
    (S : LocalTxSetup c gwMsCm [] validCreateMarketIx abiVaultPid)
    (hd : c.accts abiDexKey = some d) (hdo : d.owner = abiVaultPid) (hds : d.data.size = Dex.size.toNat)
    (hdR : Dex.readBytes d.data =
      { zeroDex with
        magic := MAGIC_DEX, vaultBump := 255, decimals := 6, allowFreeze := 0,
        nextMarketId := 1, quoteMint := abiWMintKey, vaultPda := abiVaultKey })
    (hm : c.accts abiWMktKey = some m) (hmo : m.owner = abiVaultPid) (hms : m.data.size = Market.size.toNat)
    (hmm : byteArrayReadU32 m.data 0 = 0) :
    ∃ t, Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx c gwMsCm [] validCreateMarketIx abiVaultPid) = .ok () t := by
  have hLen : 4 ≤ gwMsCm.length := by decide
  have hIxPos : 0 < validCreateMarketIx.size := by decide
  have hOp : byteArrayRead validCreateMarketIx 0 = IxOp.createMarket := by decide
  have hIx81 : validCreateMarketIx.size = 81 := by decide
  have hUnp := TxForward.fwd_unpack4 S.slots PErr.aliasedAccounts hLen (fun j _ => S.nonDup j)
  let idx := VerifiedHandler.prefixIndex 4 hLen
  let x0 := Query.inputs c gwMsCm [] validCreateMarketIx abiVaultPid idx
  have hCurEq : (⟨slot4 (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2) (S.slots.slotPtr 3),
      TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr⟩ : Query.Cursor (Fin 4)) =
      Query.slotCursor S.slots idx := by
    have hSlotEq : slot4 (S.slots.slotPtr 0) (S.slots.slotPtr 1) (S.slots.slotPtr 2) (S.slots.slotPtr 3) =
        fun j : Fin 4 => S.slots.slotPtr (idx j).val := by
      funext j
      rcases j with ⟨jv, hjv⟩
      have hC : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 := by omega
      rcases hC with rfl | rfl | rfl | rfl
      all_goals rfl
    unfold Query.slotCursor
    rw [hSlotEq]
  have hAc0 : x0.acct 0 = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
  have hAc1 : x0.acct 1 = m := AgaveAuto.acctOrEmpty_eq_of_lookup hm
  have hD0Mag : byteArrayReadU32 d.data 0 = MAGIC_DEX := congrArg Dex.magic hdR
  have hD0Mint : byteArrayReadPubkey d.data Dex.quoteMintOff.toNat = abiWMintKey := congrArg Dex.quoteMint hdR
  have hD0Mid : byteArrayReadU64 d.data Dex.nextMarketIdOff.toNat = 1 := congrArg Dex.nextMarketId hdR
  have hBnd1 : createMarketValidateHandler.toUpdateEv.read.bounded x0 := by
    have hIxLt0 : x0.ix.size < 2 ^ 64 := by
      change validCreateMarketIx.size < 2 ^ 64
      decide
    change (VerifiedHandler.guardedRead createMarketValidateHandler.specs createMarketValidateHandler.errAlias
      createMarketValidateHandler.distinct createMarketValidateHandler.read).bounded x0
    refine ⟨VerifiedHandler.checkSpecs_bounded _ (fun p hp => by
      simp only [createMarketValidateHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      all_goals decide) x0, fun _ _ =>
      ⟨VerifiedHandler.checkDistinct_bounded _ _ x0, fun _ _ => ?_⟩⟩
    refine ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨⟨(by
        dsimp only [Query.Key.fits]
        change AccountRegion.fits (UInt64.ofNat (x0.acct 0).data.size).toNat Dex.quoteMintOff.toNat 32
        rw [hAc0, hds]
        decide), trivial⟩, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ =>
      ⟨⟨hIxLt0, by decide⟩, fun _ _ =>
      ⟨⟨hIxLt0, by decide⟩, fun _ _ =>
      ⟨(by
        change AccountRegion.fits (UInt64.ofNat (x0.acct 0).data.size).toNat Dex.nextMarketIdOff.toNat 8
        rw [hAc0, hds]
        decide), fun _ _ =>
      ⟨⟨hIxLt0, by decide⟩, fun _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hRead1 : createMarketValidateHandler.toUpdateEv.read.eval x0 =
      .ok ((byteArrayReadU64 validCreateMarketIx 1, byteArrayReadU64 validCreateMarketIx 9,
            byteArrayReadU64 validCreateMarketIx 17, byteArrayReadU64 validCreateMarketIx 25,
            byteArrayReadU64 validCreateMarketIx 33),
           (byteArrayReadU64 validCreateMarketIx 41, byteArrayReadU64 validCreateMarketIx 49,
            byteArrayReadU64 validCreateMarketIx 65, byteArrayReadU64 validCreateMarketIx 73),
           (0, 0, 1, 0)) := by
    change (VerifiedHandler.guardedRead createMarketValidateHandler.specs createMarketValidateHandler.errAlias
      createMarketValidateHandler.distinct createMarketValidateHandler.read).eval x0 = _
    rw [VerifiedHandler.guardedRead_eval_ok_iff]
    refine ⟨fun p hp => ?_, fun _ hp => (by cases hp), ?_⟩
    · simp only [createMarketValidateHandler, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp only [adminDexSpec]
        refine ⟨fun _ => rfl, fun h => (by cases h), ?_, ?_, fun _ _ h => (by cases h), fun _ _ h => ?_⟩
        · change (x0.acct 0).owner = abiVaultPid
          exact hAc0.symm ▸ hdo
        · intro _
          change Dex.size ≤ UInt64.ofNat (x0.acct 0).data.size
          rw [hAc0, hds]
          exact UInt64.le_refl _
        · cases h
          change byteArrayReadU32 (x0.acct 0).data 0 = MAGIC_DEX
          exact hAc0.symm ▸ hD0Mag
      · dsimp only [freshAccountSpec]
        refine ⟨fun _ => rfl, fun h => (by cases h), ?_, ?_, fun _ _ h => (by cases h), fun _ _ h => ?_⟩
        · change (x0.acct 1).owner = abiVaultPid
          exact hAc1.symm ▸ hmo
        · intro _
          change Market.size ≤ UInt64.ofNat (x0.acct 1).data.size
          rw [hAc1, hms]
          exact UInt64.le_refl _
        · cases h
          change byteArrayReadU32 (x0.acct 1).data 0 = 0
          exact hAc1.symm ▸ hmm
    · have hKey2 : x0.key 2 = abiWMintKey := rfl
      have hIx0 : x0.ix = validCreateMarketIx := rfl
      simp only [createMarketValidateHandler, optArgU64, optArgPubkeyOr,
        Query.query_bind, Query.same, Query.check, Query.size, Query.word, Query.arg,
        Query.pure, Query.Key.get, Pure.pure,
        hAc0, hAc1, hds, hD0Mint, hD0Mid, hms, hKey2, hIx0, Except.ok.injEq, exists_eq_left']
      refine ⟨(), rfl, (), rfl, (), rfl, ?_⟩
      decide +kernel
  have hGe81 : decide ((Query.slotCursor S.slots idx).ix.len ≥ 81) = true := by
    rw [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    change 81 ≤ S.slots.ixSlice.len.toNat
    rw [S.slots.ixSlice_len_toNat, hIx81]
    exact Nat.le_refl 81
  have hRun1 : createMarketValidateHandler.run (SolanaM.pure 0) (Query.slotCursor S.slots idx) S.slots.sPre =
      .ok () (S.slots.sPre.writeU64 (S.slots.dataPtr 0 + Dex.nextMarketIdOff) 2) := by
    change createMarketValidateHandler.toUpdateEv.run (SolanaM.pure 0)
      (Query.slotCursor S.slots idx) S.slots.sPre = _
    unfold DslEvent.UpdateEv.run
    simp only [SolanaM.require, hGe81, ↓reduceIte, Bind.bind, SolanaM.bind, SolanaM.pure]
    rw [createMarketValidateHandler.toUpdateEv.read.valid
        (Query.decodeSlots S.slots idx (fun j => S.nonDup _) (MemStackOr.refl _ _) (by
          change 81 ≤ validCreateMarketIx.size
          omega)) hBnd1, hRead1]
    dsimp only [Query.result]
    rw [Scalar.valid]
    dsimp only [VerifiedHandlerEv.toUpdateEv]
    have hCmp1 : (createMarketValidateHandler.compute
        ((byteArrayReadU64 validCreateMarketIx 1, byteArrayReadU64 validCreateMarketIx 9,
          byteArrayReadU64 validCreateMarketIx 17, byteArrayReadU64 validCreateMarketIx 25,
          byteArrayReadU64 validCreateMarketIx 33),
         (byteArrayReadU64 validCreateMarketIx 41, byteArrayReadU64 validCreateMarketIx 49,
          byteArrayReadU64 validCreateMarketIx 65, byteArrayReadU64 validCreateMarketIx 73),
         (0, 0, 1, 0)) 0).eval = .ok 2 := rfl
    rw [hCmp1]
    rfl
  let s1 := S.slots.sPre.writeU64 (S.slots.dataPtr 0 + Dex.nextMarketIdOff) 2
  obtain ⟨wClk, hClkOk⟩ : ∃ wClk, Kernels.getClockSlot s1 = .ok c.slot wClk := by
    have hSp : s1.stackSp = STACK_MEM_HI := rfl
    have hSl : s1.slot = c.slot := rfl
    have hRoom : StackRoom s1 41 := ⟨by
      rw [hSp]
      decide, by
      rw [hSp]
      exact Nat.le_refl _⟩
    have hAl : s1.stackSp.toNat % 8 = 0 := by
      rw [hSp]
      decide
    obtain ⟨rClk, wClk, hClk, hREq, _⟩ := TxForward.fwd_getClockSlot s1 hRoom hAl
    exact ⟨wClk, (kGetClockSlot_eq s1 hSp).trans (hSl ▸ hREq ▸ hClk.run)⟩
  have hIxLen : (TxBuilderAuto.ixSlice S.slots).len = 81 := by
    change UInt64.ofNat validCreateMarketIx.size = 81
    rw [hIx81]
    rfl
  have hRun2 : ∃ s2,
      createMarketInitHandler.run Kernels.getClockSlot (Query.slotCursor S.slots idx) s1 = .ok () s2 :=
    createMarketInit_run_ok (Query.slotCursor S.slots idx) s1 wClk c.slot hIxLen hClkOk
  obtain ⟨s2, hR2⟩ := hRun2
  refine ⟨s2, ?_⟩
  have hDisp := Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route S hIxPos
  rw [hOp] at hDisp
  change Percolator.Core.dispatch ACC_MEM_LO S.slots.sPre = .ok () s2
  rw [hDisp]
  change handleCreateMarket ACC_MEM_LO S.slots.sPre = .ok () s2
  rw [Percolator.Verify.CreateMarketDslSpec.handleCreateMarket_eq]
  have hUnpCm : Lifecycle.CreateMarketAccs.unpack ACC_MEM_LO S.slots.sPre =
      .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2, S.slots.slotPtr 3,
        TxBuilderAuto.ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre := by
    unfold Lifecycle.CreateMarketAccs.unpack
    rw [CheckedDispatch.bind_ok hUnp.run]
    rfl
  rw [CheckedDispatch.bind_ok hUnpCm]
  dsimp only
  rw [hCurEq, CheckedDispatch.bind_ok hRun1, CheckedDispatch.bind_ok hR2]
  simp [hIxLen]

/-! ## 3. 5-Step Genesis Witness (`InitDex → CreateMarket → InitPortfolio → Deposit → Withdraw`) -/

theorem gw_signed_ok {sg : List Pubkey} (h : ∀ k ∈ sg, k ≠ concreteTypedWorld.vaultKey) :
    ExtendedSignerOk concreteTypedWorld.isOffCurve concreteTypedWorld.allowedSigners
      concreteTypedWorld.allowedInboundPdas sg := fun k hk =>
  (Classical.em (concreteTypedWorld.isOffCurve k)).elim
    (fun hO => Or.inr ⟨h k hk, hO⟩)
    (fun hN => Or.inl ⟨h k hk, hN⟩)

private theorem dex_readBytes_readByteArray (s : SvmState) (base : Ptr)
    (hNW : base.toNat + Dex.size.toNat < UInt64.size) :
    Dex.readBytes (readByteArray s base Dex.size.toNat) = Dex.read s base := by
  have hSz : Dex.size.toNat = 136 := rfl
  have hU64 : UInt64.size = 18446744073709551616 := rfl
  have rU32 (o : UInt64) (ho : o.toNat + 4 ≤ Dex.size.toNat) :
      byteArrayReadU32 (readByteArray s base Dex.size.toNat) o.toNat = s.readU32 (base + o) := by
    simpa [UInt64.ofNat_toNat] using
      byteArrayReadU32_readByteArray s base Dex.size.toNat o.toNat ho (by omega)
  have rU8 (o : UInt64) (ho : o.toNat < Dex.size.toNat) :
      byteArrayRead (readByteArray s base Dex.size.toNat) o.toNat = s.readU8 (base + o) := by
    have h := byteArrayRead_readByteArray s base Dex.size.toNat o.toNat ho
    rw [UInt64.ofNat_toNat] at h
    exact h
  have rU64 (o : UInt64) (ho : o.toNat + 8 ≤ Dex.size.toNat) :
      byteArrayReadU64 (readByteArray s base Dex.size.toNat) o.toNat = s.readU64 (base + o) := by
    simpa [UInt64.ofNat_toNat] using
      byteArrayReadU64_readByteArray s base Dex.size.toNat o.toNat ho (by omega)
  have rPk (o : UInt64) (ho : o.toNat + 32 ≤ Dex.size.toNat) :
      byteArrayReadPubkey (readByteArray s base Dex.size.toNat) o.toNat = readPubkey s (base + o) := by
    simpa [UInt64.ofNat_toNat] using
      byteArrayReadPubkey_readByteArray s base Dex.size.toNat o.toNat ho (by omega)
  unfold Dex.readBytes Dex.read
  rw [rU32 Dex.magicOff (by decide), rU8 Dex.versionOff (by decide), rU8 Dex.vaultBumpOff (by decide),
    rU8 Dex.decimalsOff (by decide), rU8 Dex.allowFreezeOff (by decide), rPk Dex.quoteMintOff (by decide),
    rPk Dex.vaultPdaOff (by decide), rU64 Dex.nextMarketIdOff (by decide), rU64 Dex.nextPortfolioIdOff (by decide),
    rU64 Dex.vaultBalanceOff (by decide), rU64 Dex.totalCapitalOff (by decide),
    rU64 Dex.totalInsuranceOff (by decide), rU64 Dex.totalResidualOff (by decide),
    rU64 Dex.totalRewardsOff (by decide), rU64 Dex.totalBufferOff (by decide)]

structure GwStep1State (c : Chain) (d v : ChainAcct) (nextId : UInt64) : Prop where
  hd : c.accts abiDexKey = some d
  hv : c.accts abiVaultKey = some v
  hDOwn : d.owner = abiVaultPid
  hDSz : d.data.size = Dex.size.toNat
  hDLam : d.lamports = 1
  hDStruct : Dex.readBytes d.data = { zeroDex with
    magic := MAGIC_DEX, vaultBump := 255, decimals := 6,
    nextMarketId := nextId, quoteMint := abiWMintKey, vaultPda := abiVaultKey }
  hVOwn : v.owner = splTokenProgId
  hVSz : v.data.size = 165
  hVLam : v.lamports ≠ 0
  hVNat : v.splIsNative = 0
  hVAmt0 : v.splAmount = 0
  hVExec : v.executable = false
  hAdmSz : ∀ aA, c.accts abiWOwnerKey = some aA → aA.data.size = 0
  hPfl : c.accts abiWPflKey = some nvFreshPfl
  hUsr : c.accts abiWDestKey = some openUserTokAcct
  hMnt : c.accts abiWMintKey = some abiMintAcct
  hTokNone : c.accts splTokenProgId = none

theorem gw_step0_gen :
    let c1 := runCore gwC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0
    ∃ (gen : CoreGenesisInit concreteTypedWorld gwC0 c1) (d1 v1 : ChainAcct),
      gen.ms = nvMs0 ∧ GwStep1State c1 d1 v1 1 ∧ c1.accts abiWMktKey = some freshMktAcct := by
  intro c1
  obtain ⟨t0, hDisp0Nv, hD0Read, hLam0T, hNat0T, hAdmSz0T, hAdmOwn0T⟩ := nvStep0_ok_state
  have hDisp0 : Percolator.Core.dispatch ACC_MEM_LO
      (serializeTx gwC0 nvMs0 [abiWOwnerKey] nvIx0 abiVaultPid) = .ok () t0 := by
    rw [gwC0_serialize_step0_eq]
    exact hDisp0Nv
  have hOk0 : coreOk gwC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0 = true := coreOk_of_ok hDisp0
  have hC1Commit : c1 = commitTx gwC0 nvMs0 [abiWOwnerKey] t0 := runCore_of_dispatch_ok hDisp0
  have hL0 : Live gwC0 nvMs0 := (gwC0_ledgerFunds.transfer nvMs0).existing
  obtain ⟨_, _, _, _, _, _, _, _, d1, v1, hMs0,
    _, _, _, _, _, _, _, hd1, hD1Own, hD1Sz, _, _, _, _, _,
    _, _, _, _, _, _, _, _, hv1, hV1Own, hV1Sz, hV1Lam, _, _, _, _, _,
    hV1AmtFn, hFr0⟩ :=
    initDexGenesisAndVault_proved gwC0 abiVaultPid nvMs0 [abiWOwnerKey] nvIx0
      gwS0 hL0 (by decide) (by decide) hOk0
  simp only [nvMs0, initDexMetas, List.cons.injEq] at hMs0
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hMs0
  have hSlotCommit (k : Fin nvMs0.length) (hWr : metaIsWritable nvMs0 (nvMs0[k.val]'k.isLt).key = true)
      {a : ChainAcct} (ha : c1.accts (nvMs0[k.val]'k.isLt).key = some a) :
      a = readChainAcctFromSlot t0 (nvMs0[k.val]'k.isLt).key
        (accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) k.val)
        (gwC0.acctOrEmpty (nvMs0[k.val]'k.isLt).key).executable := by
    obtain ⟨j, hj, hkj, hndj, hCom⟩ := commitTx_writable_slot gwC0 nvMs0 [abiWOwnerKey] t0 hWr
    have hjk : j = k.val := Classical.byContradiction fun hne =>
      absurd hkj (txAccSpecs_nonDup_key_ne gwC0 nvMs0 [abiWOwnerKey] hj k.isLt hne hndj
        (gwS0.slots.hNonDup k (gwS0.nonDup k)))
    subst hjk
    have hac : (commitTx gwC0 nvMs0 [abiWOwnerKey] t0).accts (nvMs0[k.val]'k.isLt).key = some a := hC1Commit ▸ ha
    rw [hac] at hCom
    dsimp only at hCom
    split at hCom
    · cases hCom
    · exact Option.some.inj hCom
  have hD1Com := hSlotCommit ⟨0, by decide⟩ (by decide) hd1
  have hV1Com := hSlotCommit ⟨3, by decide⟩ (by decide) hv1
  have hPtrEq : ∀ i : Nat, accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) i =
      accPtr ACC_MEM_LO (txAccSpecs nvC0 nvMs0 [abiWOwnerKey]) i := fun i => by
    rw [gwC0_txAccSpecs_eq_nvC0]
  have hD1Lam : d1.lamports = 1 := by
    rw [hD1Com]
    change t0.readU64 (accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) 0 + ABI.accLamportsOffset) = 1
    rw [hPtrEq 0]
    exact hLam0T
  have hD1Struct : Dex.readBytes d1.data = { zeroDex with
      magic := MAGIC_DEX, vaultBump := 255, decimals := 6,
      nextMarketId := 1, quoteMint := abiWMintKey, vaultPda := abiVaultKey } := by
    have hD1Data : d1.data = readByteArray t0 (nvS0.slots.dataPtr 0) Dex.size.toNat := by
      have h0 : d1.data = readByteArray t0 (nvS0.slots.dataPtr 0)
          (t0.readU64 (nvS0.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat := by
        rw [hD1Com]
        change readByteArray t0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) 0))
          (t0.readU64 (accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) 0 + ABI.accDataLenOffset)).toNat = _
        rw [hPtrEq 0]
        rfl
      have hL : (t0.readU64 (nvS0.slots.slotPtr 0 + ABI.accDataLenOffset)).toNat = Dex.size.toNat := by
        have hS := congrArg ByteArray.size h0
        rw [readByteArray_size] at hS
        exact hS.symm.trans hD1Sz
      rw [h0, hL]
    have hD1Base := (nvS0.facts 0 (by decide)).dataSpan
    have hPreSz0 : (nvS0.slots.acct ⟨0, by decide⟩).data.size = Dex.size.toNat := by
      have hEq0 : nvC0.acctOrEmpty abiDexKey = nvFreshDex := AgaveAuto.acctOrEmpty_eq_of_lookup rfl
      change (nvC0.acctOrEmpty abiDexKey).data.size = Dex.size.toNat
      rw [hEq0]
      decide +kernel
    have hNW0 : (nvS0.slots.dataPtr 0).toNat + Dex.size.toNat < UInt64.size := by
      have h2 := hD1Base.2
      rw [hPreSz0] at h2
      change (AccountView.dataPtr (nvS0.slots.slotPtr 0)).toNat + Dex.size.toNat < UInt64.size
      have hSz1 : (UInt64.ofNat Dex.size.toNat).toNat = 136 := rfl
      have hSz2 : Dex.size.toNat = 136 := rfl
      have hU64 : UInt64.size = 18446744073709551616 := rfl
      omega
    rw [hD1Data, dex_readBytes_readByteArray t0 (nvS0.slots.dataPtr 0) hNW0]
    exact hD0Read
  have hV1Nat : v1.splIsNative = 0 := by
    have hV1Data : v1.data = readByteArray t0 (nvS0.slots.dataPtr 3) 165 := by
      have h0 : v1.data = readByteArray t0 (nvS0.slots.dataPtr 3)
          (t0.readU64 (nvS0.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat := by
        rw [hV1Com]
        change readByteArray t0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) 3))
          (t0.readU64 (accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) 3 + ABI.accDataLenOffset)).toNat = _
        rw [hPtrEq 3]
        rfl
      have hL : (t0.readU64 (nvS0.slots.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 := by
        have hS := congrArg ByteArray.size h0
        rw [readByteArray_size] at hS
        exact hS.symm.trans hV1Sz
      rw [h0, hL]
    have hi3 := nvS0.slots.slot_info (nvS0.nonDup ⟨3, by decide⟩)
    dsimp only at hi3
    have hMaxI : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hD3ToNat : (nvS0.slots.dataPtr 3).toNat = (nvS0.slots.slotPtr 3).toNat + 88 :=
      dataPtr_toNat_of_lt (a := nvS0.slots.slotPtr 3) (by omega)
    unfold ChainAcct.splIsNative
    rw [hV1Data, byteArrayReadU32_readByteArray t0 (nvS0.slots.dataPtr 3) 165 109 (by decide) (by omega)]
    exact hNat0T
  have hV1Exec : v1.executable = false := by
    rw [hV1Com]
    have hV0None : gwC0.accts abiVaultKey = none := by decide
    change (gwC0.acctOrEmpty abiVaultKey).executable = false
    simp [Chain.acctOrEmpty, hV0None]
  have hAdmFacts : ∀ aA, c1.accts abiWOwnerKey = some aA → aA.data.size = 0 ∧ aA.owner = systemProgId := by
    intro aA haA
    have hACom := hSlotCommit ⟨1, by decide⟩ (by decide) haA
    rw [hACom]
    refine ⟨?_, ?_⟩
    · change (readByteArray t0 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) 1))
        (t0.readU64 (accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) 1 + ABI.accDataLenOffset)).toNat).size = 0
      rw [hPtrEq 1, readByteArray_size]
      change (t0.readU64 (nvS0.slots.slotPtr 1 + ABI.accDataLenOffset)).toNat = 0
      rw [hAdmSz0T]
      rfl
    · change accOwner t0 (accPtr ACC_MEM_LO (txAccSpecs gwC0 nvMs0 [abiWOwnerKey]) 1) = systemProgId
      rw [hPtrEq 1]
      exact hAdmOwn0T
  let hGen : CoreGenesisInit concreteTypedWorld gwC0 c1 :=
    { ms := nvMs0, sg := [abiWOwnerKey], ix := nvIx0, setup := gwS0,
      ixPos := by decide, isInitDex := by decide, ok := hOk0,
      dexSlot := rfl, vaultSlot := rfl, nonNativeMint := by decide,
      noPreMktPfl := fun k a hkd hka hkv ha hOwn => by
        obtain ⟨hMem, hKeyA⟩ := gwC0_accts_mem ha
        simp only [gwAccts0, nvAccts0, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hKeyA.symm hkd
        · exact absurd hKeyA.symm hka
        · exact absurd hOwn (by decide)
        · refine ⟨fun ⟨hSz, _⟩ => ?_, fun ⟨_, hMag⟩ => ?_⟩
          · have hS : nvFreshPfl.data.size = PflOff.size.toNat := by decide +kernel
            rw [hS] at hSz
            exact absurd hSz (by decide)
          · have hM : (PortfolioHeader.readBytes nvFreshPfl.data).magic = 0 := by decide +kernel
            rw [hM] at hMag
            exact absurd hMag (by decide)
        · exact absurd hOwn (by decide)
        · refine ⟨fun ⟨_, hMag⟩ => ?_, fun ⟨hSz, _⟩ => ?_⟩
          · have hM : (Market.readBytes freshMktAcct.data).magic = 0 := by decide +kernel
            rw [hM] at hMag
            exact absurd hMag (by decide)
          · have hS : freshMktAcct.data.size = Market.size.toNat := by decide +kernel
            rw [hS] at hSz
            exact absurd hSz (by decide),
      noFreshWrt := fun k hkd hka hkv _ => by
        change k ≠ abiDexKey at hkd
        change k ≠ abiWOwnerKey at hka
        change k ≠ abiVaultKey at hkv
        unfold nvMs0 initDexMetas metaIsWritable
        simp [Ne.symm hkd, Ne.symm hka, Ne.symm hkv],
      adminNotCore := by
        cases hA : c1.accts abiWOwnerKey with
        | none => exact Or.inl hA
        | some aA =>
          refine Or.inr fun aB hB => ?_
          rw [Option.some.inj (hB.symm.trans hA), (hAdmFacts aA hA).2]
          decide,
      postEq := rfl }
  have hV1LamNe : v1.lamports ≠ 0 := by
    intro hZ
    rw [hZ] at hV1Lam
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
  have hc1Mkt : c1.accts abiWMktKey = some freshMktAcct :=
    (hFr0 abiWMktKey (by decide) (by decide) (by decide) (fun h => by cases h)).trans rfl
  have hc1Pfl : c1.accts abiWPflKey = some nvFreshPfl :=
    (hFr0 abiWPflKey (by decide) (by decide) (by decide) (fun h => by cases h)).trans rfl
  have hc1Usr : c1.accts abiWDestKey = some openUserTokAcct :=
    (hFr0 abiWDestKey (by decide) (by decide) (by decide) (fun h => by cases h)).trans rfl
  have hc1Mnt : c1.accts abiWMintKey = some abiMintAcct :=
    (hFr0 abiWMintKey (by decide) (by decide) (by decide) (fun h => by cases h)).trans rfl
  have hc1TokNone : c1.accts splTokenProgId = none :=
    (hFr0 splTokenProgId (by decide) (by decide) (by decide) (fun _ => by
      unfold nvMs0 initDexMetas metaIsWritable
      decide)).trans rfl
  exact ⟨hGen, d1, v1, rfl, ⟨hd1, hv1, hD1Own, hD1Sz, hD1Lam, hD1Struct,
    hV1Own, hV1Sz, hV1LamNe, hV1Nat, hV1AmtFn (by decide), hV1Exec,
    fun aA haA => (hAdmFacts aA haA).1, hc1Pfl, hc1Usr, hc1Mnt, hc1TokNone⟩, hc1Mkt⟩

theorem gw_step1_createMarket {c1 : Chain} {d1 v1 : ChainAcct}
    (st1 : GwStep1State c1 d1 v1 1) (hc1Mkt : c1.accts abiWMktKey = some freshMktAcct) :
    ∃ t1 d2 m2,
      let c2 := commitTx c1 gwMsCm [] t1
      CorePostGenesisTrace concreteTypedWorld c1 [⟨.live .createMarket, c1, c2⟩] c2 ∧
      GwStep1State c2 d2 v1 2 ∧
      c2.accts abiWMktKey = some m2 ∧
      (Market.readBytes m2.data).magic = MAGIC_MARKET ∧
      (Market.readBytes m2.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m2.data).adlLong = ADL_ONE ∧
      (Market.readBytes m2.data).kLong = K_ZERO := by
  have hSCm : LocalTxSetup c1 gwMsCm [] validCreateMarketIx abiVaultPid := by
    refine LocalTxSetup.ofLookups ?_ (by decide) (by decide) (by decide +kernel)
    intro m hm a ha
    simp only [gwMsCm, createMarketMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rw [Option.some.inj (ha.symm.trans st1.hd), st1.hDSz]
      decide
    · rw [Option.some.inj (ha.symm.trans hc1Mkt)]
      decide +kernel
    · rw [Option.some.inj (ha.symm.trans st1.hMnt)]
      decide +kernel
    · rw [st1.hAdmSz a ha]
      decide
  obtain ⟨t1, hDisp1⟩ := gw_createMarket_fwd hSCm st1.hd st1.hDOwn st1.hDSz st1.hDStruct
    hc1Mkt rfl (by decide +kernel) (by decide +kernel)
  have hRun1 : handleCreateMarket ACC_MEM_LO
      (serializeTx c1 gwMsCm [] validCreateMarketIx abiVaultPid) = .ok () t1 :=
    (Percolator.Verify.PromiseCoreWindDownCranksFwd.dispatch_route hSCm (by decide)).symm.trans hDisp1
  have hTr1 : CorePostGenesisTrace concreteTypedWorld c1
      [⟨.live .createMarket, c1, commitTx c1 gwMsCm [] t1⟩] (commitTx c1 gwMsCm [] t1) :=
    CorePostGenesisTrace.core .createMarket .start hSCm.bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave concreteTypedWorld.progId)
      (defaultCpiHandler_token2022NoOwnerEscalation concreteTypedWorld.progId)
      (gw_signed_ok fun _ h => by cases h) hRun1 (fun h => by cases h)
      (Or.inl ⟨by decide, by decide, by decide, by decide⟩)
  obtain ⟨b, d0, m0, hd0, hm0, _, szM, _, wd, wm, frame, dexR, _, _, mktF⟩ :=
    Percolator.Verify.AbstractSimpleSpecs.createMarket_effect hSCm.bounds hRun1
  have hD0Eq : d0 = d1 := Option.some.inj (hd0.symm.trans st1.hd)
  have hM0Eq : m0 = freshMktAcct := Option.some.inj (hm0.symm.trans hc1Mkt)
  subst d0
  subst m0
  have hDirty : MemStackOr hSCm.slots.sPre t1
      (TxCommitFrame.dirtyData hSCm.slots [⟨0, by decide⟩, ⟨1, by decide⟩]) :=
    frame.weaken fun x hx => by
      rcases hx with h0 | h1
      · refine ⟨⟨0, by decide⟩, by decide, hSCm.nonDup ⟨0, by decide⟩, ?_⟩
        have hEqO : hSCm.slots.acct ⟨0, by decide⟩ = d1 := AgaveAuto.acctOrEmpty_eq_of_lookup st1.hd
        change inSpan (hSCm.slots.dataPtr 0) Dex.size x at h0
        unfold inSpan at h0
        unfold inSpanNat
        dsimp only
        rw [hEqO, st1.hDSz]
        omega
      · refine ⟨⟨1, by decide⟩, by decide, hSCm.nonDup ⟨1, by decide⟩, ?_⟩
        have hEqO : hSCm.slots.acct ⟨1, by decide⟩ = freshMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hc1Mkt
        change inSpan (hSCm.slots.dataPtr 1) Market.size x at h1
        unfold inSpan at h1
        unfold inSpanNat
        dsimp only
        rw [hEqO, szM]
        omega
  have hDirtyB : MemStackOr b.tx.sPre t1 (b.tx.inDirtyDataSlots [0, 1]) :=
    frame.weaken fun x hx => by
      rcases hx with h0 | h1
      · refine ⟨⟨0, by decide⟩, by simp, b.allNonDup 0, ?_⟩
        have hEqO : b.tx.acct ⟨0, by decide⟩ = d1 := AgaveAuto.acctOrEmpty_eq_of_lookup st1.hd
        change inSpan (b.tx.dataPtr 0) Dex.size x at h0
        unfold inSpan at h0
        unfold inSpanNat
        dsimp only
        rw [hEqO, st1.hDSz]
        omega
      · refine ⟨⟨1, by decide⟩, by simp, b.allNonDup 1, ?_⟩
        have hEqO : b.tx.acct ⟨1, by decide⟩ = freshMktAcct := AgaveAuto.acctOrEmpty_eq_of_lookup hc1Mkt
        change inSpan (b.tx.dataPtr 1) Market.size x at h1
        unfold inSpan at h1
        unfold inSpanNat
        dsimp only
        rw [hEqO, szM]
        omega
  have hLiveCm : Live c1 gwMsCm := by
    intro k hWr a ha
    simp [gwMsCm, createMarketMetas, metaIsWritable] at hWr
    rcases hWr with rfl | rfl
    · rw [Option.some.inj (ha.symm.trans st1.hd), st1.hDLam]
      decide
    · rw [Option.some.inj (ha.symm.trans hc1Mkt)]
      decide
  obtain ⟨d2, hd2, hD2Own, hD2Sz, _, hD2Read⟩ := Dex.readBytes_commitTx b.tx rfl hDirtyB
    (b.allNonDup 0) st1.hd (Nat.le_of_eq st1.hDSz.symm) wd (hLiveCm _ wd _ st1.hd)
  obtain ⟨m2, hm2, _, _, _, hM2Read⟩ := Market.readBytes_commitTx b.tx rfl hDirtyB
    (b.allNonDup 1) hc1Mkt (Nat.le_of_eq szM.symm) wm (hLiveCm _ wm _ hc1Mkt)
  have hD2Lam : d2.lamports = 1 :=
    ((commitTx_hdr_preserved hSCm hDirty ⟨0, by decide⟩ (by decide) st1.hd hd2).1).trans st1.hDLam
  have hD2Struct : Dex.readBytes d2.data = { zeroDex with
      magic := MAGIC_DEX, vaultBump := 255, decimals := 6,
      nextMarketId := 2, quoteMint := abiWMintKey, vaultPda := abiVaultKey } := by
    rw [hD2Read.trans dexR]
    change { Dex.readBytes d1.data with nextMarketId := (Dex.readBytes d1.data).nextMarketId + 1 } = _
    rw [st1.hDStruct]
    rfl
  have hUnt : ∀ k, k ≠ abiDexKey → k ≠ abiWMktKey →
      (c1.accts k = none → metaIsWritable gwMsCm k = false) →
      (commitTx c1 gwMsCm [] t1).accts k = c1.accts k := fun k hkd hkm hNew =>
    b.tx.commitTx_untouched_of_memStackOr rfl
      (hDirtyB.weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots)
      (fun idx _ he hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h0 | h1
        · exact hkd (he.symm.trans (congrArg b.tx.key (Fin.ext (show idx.val = (⟨0, by decide⟩ : Fin 4).val from h0))))
        · exact hkm (he.symm.trans (congrArg b.tx.key (Fin.ext (show idx.val = (⟨1, by decide⟩ : Fin 4).val from h1)))))
      hNew (hLiveCm k)
  simp only [Percolator.Verify.AbstractSimpleSpecs.mktFields, Prod.mk.injEq] at mktF
  have hNotWr : ∀ k, k ≠ abiDexKey → k ≠ abiWMktKey → metaIsWritable gwMsCm k = false := fun k hkd hkm => by
    unfold gwMsCm createMarketMetas metaIsWritable
    simp [Ne.symm hkd, Ne.symm hkm]
  exact ⟨t1, d2, m2, hTr1,
    ⟨hd2, (hUnt abiVaultKey (by decide) (by decide) fun _ => hNotWr _ (by decide) (by decide)).trans st1.hv,
      hD2Own.trans st1.hDOwn, hD2Sz.trans st1.hDSz, hD2Lam, hD2Struct,
      st1.hVOwn, st1.hVSz, st1.hVLam, st1.hVNat, st1.hVAmt0, st1.hVExec,
      fun aA haA => st1.hAdmSz aA
        ((hUnt abiWOwnerKey (by decide) (by decide) fun _ => hNotWr _ (by decide) (by decide)).symm.trans haA),
      (hUnt abiWPflKey (by decide) (by decide) fun _ => hNotWr _ (by decide) (by decide)).trans st1.hPfl,
      (hUnt abiWDestKey (by decide) (by decide) fun _ => hNotWr _ (by decide) (by decide)).trans st1.hUsr,
      (hUnt abiWMintKey (by decide) (by decide) fun _ => hNotWr _ (by decide) (by decide)).trans st1.hMnt,
      (hUnt splTokenProgId (by decide) (by decide) fun _ => hNotWr _ (by decide) (by decide)).trans st1.hTokNone⟩,
    hm2, hM2Read ▸ mktF.1, hM2Read ▸ mktF.2.1, hM2Read ▸ mktF.2.2.1, hM2Read ▸ mktF.2.2.2⟩

end Percolator.Verify.CoreGenesisTraceWitnessBase

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.CoreGenesisTraceWitnessBase."
