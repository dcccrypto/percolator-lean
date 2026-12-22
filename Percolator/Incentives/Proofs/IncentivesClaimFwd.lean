import Percolator.Incentives.Proofs.IncentivesClaimFwdPrefix
import Percolator.Incentives.Abi.Incentives

/-!
# Percolator.Incentives.Proofs.IncentivesClaimFwd

Universal forward liveness proof for Op 3 (`Op3ClaimEpochForward` + `Op3ClaimEpochForwardNV`)
directly over REAL compiled `Percolator.IncentivesModule.dispatch` + `defaultCpiHandler`,
composing `claimPrefix_forward` with `SignedMint` + `CpiMarshalForward.of_wire_forward` +
`mintTo_handler_succeeds`.
-/
namespace Percolator.Incentives.Proofs

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.CheckedDispatch
open LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiSlotEffect LeanSVM.Verify.SignedMint LeanSVM.Verify.CpiStaging
open LeanSVM.Verify.ConstructiveTokenOpsAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiCommitAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Incentives.Audit Percolator.Incentives.Abi
open Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.TypedCertifiedIncentivesModule

private theorem op3_mint_forward {c : Chain} {pid : Pubkey}
    {cfg pool chk owner mint destTok incAuth tokProg : TxAccMeta} {rest : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {payout : UInt64} {mid : SvmState}
    (S : LocalTxSetup c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      sg ix pid)
    (hLen : 1 ≤ ix.size) (hTag : byteArrayRead ix 0 = 3)
    (hMintWr : metaIsWritable
      (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      mint.key = true)
    (hDestWr : metaIsWritable
      (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      destTok.key = true)
    (hMintOwn : (c.acctOrEmpty mint.key).owner = splTokenProgId)
    (hMintSz : (c.acctOrEmpty mint.key).data.size = 82)
    (hMintExec : (c.acctOrEmpty mint.key).executable = false)
    (hDestOwn : (c.acctOrEmpty destTok.key).owner = splTokenProgId)
    (hDestSz : (c.acctOrEmpty destTok.key).data.size = 165)
    (hDestExec : (c.acctOrEmpty destTok.key).executable = false)
    (hMintInit : splMintInit (c.acctOrEmpty mint.key) = 1)
    (hMintAuthOpt : splMintAuthOpt (c.acctOrEmpty mint.key) = 1)
    (hMintAuth : splMintAuth (c.acctOrEmpty mint.key) = incAuth.key)
    (hDestInit : byteArrayRead (c.acctOrEmpty destTok.key).data 108 = 1)
    (hDestMint : byteArrayReadPubkey (c.acctOrEmpty destTok.key).data 0 = mint.key)
    (hPdaDer : pdaDerive (pda3SeedsBytes TAG_INC_MINT cfg.key (cfgOf c cfg.key).pdaBump)
      (pubkeyToBytes pid) = pubkeyToBytes incAuth.key)
    (hPdaOff : Ed25519.isOffCurveBytes (pubkeyToBytes incAuth.key) = true)
    (hSupNoOv : (splMintSupply (c.acctOrEmpty mint.key)).toNat + payout.toNat < 2 ^ 64)
    (hBalNoOv : (c.acctOrEmpty destTok.key).splAmount.toNat + payout.toNat < 2 ^ 64)
    (hPre : claimPrefix ACC_MEM_LO
      (serializeTx c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
        sg ix pid) =
      .ok (accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 7,
        accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 4,
        accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 5,
        accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 6,
        payout,
        AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c
          (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest) sg) 0),
        (cfgOf c cfg.key).pdaBump) mid) :
    incOk c pid (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest)
      sg ix = true := by
  let ms := cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest
  let s0 := serializeTx c ms sg ix pid
  have hLen8 : 8 ≤ ms.length := by simp [ms]
  have hLen8' : 8 ≤ (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth :: tokProg :: rest).length :=
    hLen8
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, payout', hp, hc1, hc2, hc3, hc4, hc5, hc6, hc7,
    hArgsEq, hCfgLen, _, _, _, _, hTokKey, _, _, _,
    hMidCpi, hMidPriv, hMidSpHi, hMidSpLo, hMidWO⟩ :=
    claimPrefix_extra (sp_ge 49 (by decide)) sp_le hPre
  obtain ⟨hMidCfg, hMidCP, hMidTx, _, hMidOrig, _⟩ :=
    claimPrefix_cfg (sp_ge 49 (by decide)) sp_le hPre
  obtain ⟨rfl, rfl, rfl, rfl⟩ := parse_eq_of_bounds S.bounds hp
  have hA1 := nextCursor_eq_of_bounds S.bounds (j := 0) (by omega) hc1
  have hA2 := nextCursor_eq_of_bounds S.bounds (j := 1) (by omega) (hA1 ▸ hc2)
  have hA3 := nextCursor_eq_of_bounds S.bounds (j := 2) (by omega) (hA2 ▸ hc3)
  have hA4 := nextCursor_eq_of_bounds S.bounds (j := 3) (by omega) (hA3 ▸ hc4)
  have hA5 := nextCursor_eq_of_bounds S.bounds (j := 4) (by omega) (hA4 ▸ hc5)
  have hA6 := nextCursor_eq_of_bounds S.bounds (j := 5) (by omega) (hA5 ▸ hc6)
  have hA7 := nextCursor_eq_of_bounds S.bounds (j := 6) (by omega) (hA6 ▸ hc7)
  subst hA1
  subst hA2
  subst hA3
  subst hA4
  subst hA5
  subst hA6
  subst hA7
  have hPayEq : payout = payout' := by
    have h := congrArg (fun t => t.2.2.2.2.1) hArgsEq
    exact h
  subst hPayEq
  have hSpanPool := slot_spanValid S (j := 1) (by omega) (sz := EpochPool.size)
    (le_size_add_pad (by decide))
  have hSpanChk := slot_spanValid S (j := 2) (by omega) (sz := ReceiptCheckpoint.size)
    (le_size_add_pad (by decide))
  have hMidWrites := hMidWO hSpanChk hSpanPool
  have hStackLo : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hRoom : StackRoom mid 369 := by
    have hSpS0 : (serializeTx c (cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth ::
        tokProg :: rest) sg ix pid).stackSp.toNat = STACK_MEM_HI.toNat := rfl
    have hStackBig : 420 ≤ STACK_MEM_HI.toNat := by decide
    exact ⟨by omega, hMidSpHi⟩
  let bump := (cfgOf c cfg.key).pdaBump
  let q : SignedMint.Request :=
    ⟨accPtr ACC_MEM_LO (txAccSpecs c ms sg) 7, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4,
     accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5, accPtr ACC_MEM_LO (txAccSpecs c ms sg) 6,
     payout, TAG_INC_MINT, AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0), bump⟩
  have hSlotInAcc (j : Nat) (hj : j < 8) :
      WireAuto.CpiBufAuto.inAccMem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) 88 := by
    have hI := serializeTx_slot_info c ms sg ix pid S.bounds (j := j) (by omega)
      (nonDup_of_local S (j := j) (by omega))
    have h1 := hI.1
    have h2 := hI.2.1
    exact ⟨by omega, by omega⟩
  have hInAcc : ∀ a ∈ SignedMint.views q, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [SignedMint.views, q, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hSlotInAcc 4 (by decide)
    · exact hSlotInAcc 5 (by decide)
    · exact hSlotInAcc 6 (by decide)
  let b := mid.stackSp - 96
  let L := SignedMint.layout q b
  obtain ⟨u, wire, hSc, hCfgU, hTxU, _, hCPU, hPdaBufU, hFlagsU, hMetasPtr, hBytes, hStageEq⟩ :=
    stage_mint_full q mid hRoom hInAcc
  have hlo := hRoom.1
  have hhi := hRoom.2
  have hlt := STACK_MEM_HI.toNat_lt
  have h96 : (96 : UInt64).toNat = 96 := rfl
  have hbNat : b.toNat = mid.stackSp.toNat - 96 := u64_sub_toNat_noWrap (by omega)
  have h272 : (272 : UInt64).toNat = 272 := rfl
  have h40 : (40 : UInt64).toNat = 40 := rfl
  have h56 : (56 : UInt64).toNat = 56 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSub : (b - 272).toNat = b.toNat - 272 := u64_sub_toNat_noWrap (by omega)
  have hPrepSp := prepared_sp_and_handler q mid b (by omega)
  have hPrepAbove : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
      (SignedMint.prepared q mid b).mem x = mid.mem x := fun x hx =>
    prepared_mem_above q mid b (by omega) rfl (by omega) x (by omega)
  have hUAboveMid : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = mid.mem x := fun x hx =>
    (wire.above x (by
      rw [hPrepSp.1]
      omega)).trans (hPrepAbove x hx)
  have hMidMem := mem_eq_of_data_writesOnly S hMidWrites
    (DirtyKeys := fun k => k = pool.key ∨ k = chk.key)
    (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · refine ⟨2, by omega, Or.inr rfl, rfl, ?_⟩
        dsimp only
        exact le_size_add_pad (by decide)
      · refine ⟨1, by omega, Or.inl rfl, rfl, ?_⟩
        dsimp only
        exact le_size_add_pad (by decide))
  have hUSlotEq (j : Nat) (hj : j < 8)
      (hClean : (ms[j]'(by omega)).key ≠ pool.key ∧ (ms[j]'(by omega)).key ≠ chk.key) :
      ∀ x, inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
        (c.acctOrEmpty (ms[j]'(by omega)).key).data.size x → u.mem x = s0.mem x := by
    intro x hx
    have hjM : j < ms.length := by omega
    have hI := serializeTx_slot_info c ms sg ix pid S.bounds hjM (nonDup_of_local S hjM)
    have h1 := hI.1
    have h2 := hI.2.1
    have hAbv : ACC_MEM_LO.toNat ≤ x.toNat := by
      have hIn1 := hx.1
      omega
    refine (hUAboveMid x hAbv).trans (hMidMem.1 x hAbv fun i hi hndi hDi hIn => ?_)
    have hNe : i ≠ j := by
      intro hEq
      subst hEq
      rcases hDi with hP | hK
      · exact hClean.1 hP
      · exact hClean.2 hK
    exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds hi hjM hNe hndi
      (nonDup_of_local S hjM) hx hIn
  have hSlotKeyU (j : Nat) (hj : j < 8)
      (hClean : (ms[j]'(by omega)).key ≠ pool.key ∧ (ms[j]'(by omega)).key ≠ chk.key) :
      readPubkey u (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) =
        (ms[j]'(by omega)).key := by
    have hjM : j < ms.length := by omega
    have hI := serializeTx_slot_info c ms sg ix pid S.bounds hjM (nonDup_of_local S hjM)
    have h1 := hI.1
    have h2 := hI.2.1
    have hkp : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 8 :=
      keyPtr_toNat_eq pid S.bounds hjM (nonDup_of_local S hjM)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine (readPubkey_eq_of_memEqRange (by
      rw [hkp]
      omega) fun x hx => ?_).trans hI.2.2.2.1
    unfold inSpan at hx
    rw [hkp] at hx
    exact hUSlotEq j hj hClean x ⟨by omega, by omega⟩
  have hNd := S.keys
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hNd
  have hClean0 : cfg.key ≠ pool.key ∧ cfg.key ≠ chk.key := ⟨hNd.1.1, hNd.1.2.1⟩
  have hClean4 : mint.key ≠ pool.key ∧ mint.key ≠ chk.key :=
    ⟨Ne.symm hNd.2.1.2.2.1, Ne.symm hNd.2.2.1.2.1⟩
  have hClean5 : destTok.key ≠ pool.key ∧ destTok.key ≠ chk.key :=
    ⟨Ne.symm hNd.2.1.2.2.2.1, Ne.symm hNd.2.2.1.2.2.1⟩
  have hClean6 : incAuth.key ≠ pool.key ∧ incAuth.key ≠ chk.key :=
    ⟨Ne.symm hNd.2.1.2.2.2.2.1, Ne.symm hNd.2.2.1.2.2.2.1⟩
  have hClean7 : tokProg.key ≠ pool.key ∧ tokProg.key ≠ chk.key :=
    ⟨Ne.symm hNd.2.1.2.2.2.2.2.1, Ne.symm hNd.2.2.1.2.2.2.2.1⟩
  have hSigned : cpiSignedBySeeds u.mem u.callerProgramId q.auth.keyPtr (b + 80) 1 = true := by
    have hB80 : b + 24 + 56 = b + 80 := by
      rw [u64_add_assoc]
      rfl
    rw [← hB80]
    have hKey0 : readPubkey u q.seed = cfg.key := hSlotKeyU 0 (by decide) hClean0
    have hKey6 : readPubkey u q.auth.keyPtr = incAuth.key := hSlotKeyU 6 (by decide) hClean6
    have hI0 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 0) (by omega)
      (nonDup_of_local S (j := 0) (by omega))
    have h1_0 := hI0.1
    have hkp0 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0).toNat + 8 :=
      keyPtr_toNat_eq pid S.bounds (j := 0) (by omega)
        (nonDup_of_local S (j := 0) (by omega))
    have hSeedNe : q.seed ≠ 0 := fun h => by
      have h0 := congrArg UInt64.toNat h
      change (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 0)).toNat = 0 at h0
      have : 0 < ACC_MEM_LO.toNat := by decide
      omega
    have h24 : (24 : UInt64).toNat = 24 := rfl
    have hB24 := u64_add_toNat_noWrap (a := b) (b := 24) (by omega)
    have hPL : u.callerProgramId.length = 32 := by
      rw [hCPU, hMidCP]
      change (pubkeyToBytes pid).length = 32
      unfold pubkeyToBytes
      simp only [List.length_append, u64ToLeBytes, List.length_cons, List.length_nil]
    refine pda3_signedBySeeds (by omega) (by omega) hSeedNe hPL hPdaBufU ?_ ?_
    · rw [hKey0, hKey6, hCPU, hMidCP]
      exact hPdaDer
    · rw [hKey6]
      exact (concreteIsOffCurvePda_iff_isOffCurveBytes _).mpr hPdaOff
  have hSeedsValid : cpiSignerSeedsValid u.mem (L.call.inv u) = true :=
    cpiSignerSeedsValid_of_signedOne u.mem (L.call.inv u) q.auth.keyPtr rfl hSigned
  have hPrepValid := op3_prep_valid_gen S hMidWrites hPrepAbove
  have hPrepSlotKey (j : Nat) (hj : j < 8)
      (hClean : (ms[j]'(by omega)).key ≠ pool.key ∧ (ms[j]'(by omega)).key ≠ chk.key) :
      accKey (SignedMint.prepared q mid b) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) =
        (ms[j]'(by omega)).key := by
    have hjM : j < ms.length := by omega
    have hI := serializeTx_slot_info c ms sg ix pid S.bounds hjM (nonDup_of_local S hjM)
    have h1 := hI.1
    have h2 := hI.2.1
    have hkp : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 8 :=
      keyPtr_toNat_eq pid S.bounds hjM (nonDup_of_local S hjM)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine (readPubkey_eq_of_memEqRange (by
      rw [hkp]
      omega) fun x hx => ?_).trans hI.2.2.2.1
    unfold inSpan at hx
    rw [hkp] at hx
    have hAbv : ACC_MEM_LO.toNat ≤ x.toNat := by omega
    exact (hPrepAbove x hAbv).trans ((hUAboveMid x hAbv).symm.trans
      (hUSlotEq j hj hClean x ⟨by omega, by omega⟩))
  have hViewsNodup : (L.views.map (accKey (SignedMint.prepared q mid b))).Nodup := by
    have hP4 := hPrepSlotKey 4 (by decide) hClean4
    have hP5 := hPrepSlotKey 5 (by decide) hClean5
    have hP6 := hPrepSlotKey 6 (by decide) hClean6
    simp only [ms, List.getElem_cons_succ, List.getElem_cons_zero] at hP4 hP5 hP6
    change [accKey (SignedMint.prepared q mid b) q.mint,
      accKey (SignedMint.prepared q mid b) q.dest,
      accKey (SignedMint.prepared q mid b) q.auth].Nodup
    rw [hP4, hP5, hP6]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨hNd.2.2.2.2.1.1, hNd.2.2.2.2.1.2.1⟩, hNd.2.2.2.2.2.1.1⟩
  have hAccWin : ∀ a ∈ L.views, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (hInAcc a ha)
  have hEntryWin : ∀ e ∈ L.entries, AccWindow e.1 := fun e he => by
    simp only [L, SignedMint.layout, metasFirstLayout, SignedMint.entries, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact hAccWin _ (by simp [L, SignedMint.layout, metasFirstLayout, SignedMint.views])
    · exact hAccWin _ (by simp [L, SignedMint.layout, metasFirstLayout, SignedMint.views])
    · exact hAccWin _ (by simp [L, SignedMint.layout, metasFirstLayout, SignedMint.views])
  have hCallerSlot (j : Nat) (hj : j < 8) :
      CallerAccount (SignedMint.prepared q mid b) (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) := by
    have hCA := LocalTxSetup.callerAccount S ⟨j, by omega⟩
    exact ⟨hCA.1, hCA.2.1, by
      rw [hPrepSp.2.2, hMidPriv]
      exact hCA.2.2⟩
  have hConsistent (j : Nat) (hj : j < 8) (mustNonExec : Bool)
      (hNE : mustNonExec = true → (c.acctOrEmpty (ms[j]'(by omega)).key).executable = false) :
      AgaveAuto.CallerSlotConsistent (SignedMint.prepared q mid b)
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j) mustNonExec :=
    callerSlotConsistent_of_valid S hPrepValid hMidOrig (by omega) hNE
  have hWrt4 : SplTokenSpecs.accCallerWritable (SignedMint.prepared q mid b) q.mint = true := by
    rw [SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds
      (hPrepSp.2.2.trans hMidPriv) (j := 4) (by omega) (nonDup_of_local S (j := 4) (by omega))]
    exact hMintWr
  have hWrt5 : SplTokenSpecs.accCallerWritable (SignedMint.prepared q mid b) q.dest = true := by
    rw [SplTokenSpecs.accCallerWritable_iff_metaIsWritable c ms sg ix pid S.bounds
      (hPrepSp.2.2.trans hMidPriv) (j := 5) (by omega) (nonDup_of_local S (j := 5) (by omega))]
    exact hDestWr
  have hBaseNone : u.cpiBaselineMem = none := hCfgU.1.trans hMidCfg.1
  have hLinkedNil : u.linkedCalleeProgs = [] := hCfgU.2.2.trans hMidCfg.2.2
  have hIxNz : L.call.ixPtr ≠ 0 := fun hz => by
    have h0 := congrArg UInt64.toNat hz
    change (b - 272).toNat = 0 at h0
    omega
  have hMetasNz : L.entries.length ≠ 0 → (L.call.inv u).metasPtr ≠ 0 := fun _ hz => by
    have h0 := congrArg UInt64.toNat (hMetasPtr.symm.trans hz)
    have hAdd40 : (b - 272 + 40).toNat = (b - 272).toNat + 40 := u64_add_toNat_noWrap (by omega)
    change (b - 272 + 40).toNat = 0 at h0
    omega
  have hInfosNz : L.views.length ≠ 0 → L.call.infosPtr ≠ 0 := fun _ hz => by
    have h0 := congrArg UInt64.toNat hz
    have hAdd88 : (b - 272 + 88).toNat = (b - 272).toNat + 88 := u64_add_toNat_noWrap (by omega)
    change (b - 272 + 88).toNat = 0 at h0
    omega
  have hMNz : (L.call.inv u).metasLen.toNat = L.entries.length := by
    have hL := congrArg List.length wire.metas
    rw [decodeCpiMetas_length] at hL
    exact hL
  have hFlagsInv : cpiMetaFlagsValid u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat =
      true := by
    rw [hMetasPtr, hMNz]
    exact hFlagsU
  -- Discharge `CpiInvokeAuto.Admitted (SignedMint.prepared q mid b) u L.call` via
  -- `mintTo_handler_succeeds` + `CpiMarshalForward.budget_of_stackPreserved`.
  have hCallee : CpiInvokeAuto.Admitted (SignedMint.prepared q mid b) u L.call := by
    intro _
    have hOrd := CpiSlotEffect.ordered wire (by
      rw [hPrepSp.1]
      omega) hInAcc rfl hViewsNodup
    let mInfo := expectedCpiInfo (SignedMint.prepared q mid b) L.call.infosPtr q.mint
    let dInfo := expectedCpiInfo (SignedMint.prepared q mid b) (L.call.infosPtr + 56) q.dest
    let aInfo := expectedCpiInfo (SignedMint.prepared q mid b) (L.call.infosPtr + 56 + 56) q.auth
    have hInfosEq : (L.call.inv u).infos = [mInfo, dInfo, aInfo] := wire.infos
    have hL3 : (L.call.inv u).metasLen = 3 := UInt64.toNat_inj.mp (by
      rw [hMNz]
      rfl)
    have hMNe := hMetasNz (by simp [L, SignedMint.layout, metasFirstLayout, SignedMint.entries])
    have hRes : resolveDefaultCpiInfos u.mem (L.call.inv u) = some [mInfo, dInfo, aInfo] := by
      have hCond : ((L.call.inv u).metasLen != 0 && (L.call.inv u).metasPtr == 0 ||
          decide ((L.call.inv u).metasLen > 255)) = false := by
        simp [hL3, beq_false_of_ne hMNe]
      rw [← resolveCpiInfos_eq_resolveDefaultCpiInfos _ _ hCond]
      exact hOrd.1
    have hTokEq : (ms[7]'(by omega)).key = splTokenProgId := by
      have hI7 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 7) (by omega)
        (nonDup_of_local S (j := 7) (by omega))
      unfold accKey at hTokKey
      rw [hI7.2.2.2.1] at hTokKey
      exact hTokKey
    have hIsTok : isSplTokenV1Inv u.mem (L.call.inv u) := by
      rw [isSplTokenV1Inv_iff_readPubkey, wire.programPtr]
      exact (hSlotKeyU 7 (by decide) hClean7).trans hTokEq
    have hUPriv : u.callerSlotPrivileges = s0.callerSlotPrivileges :=
      wire.privileges.trans (hPrepSp.2.2.trans hMidPriv)
    have hI4 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 4) (by omega)
      (nonDup_of_local S (j := 4) (by omega))
    have hI5 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 5) (by omega)
      (nonDup_of_local S (j := 5) (by omega))
    have hI6 := serializeTx_slot_info c ms sg ix pid S.bounds (j := 6) (by omega)
      (nonDup_of_local S (j := 6) (by omega))
    have hMetasEq : decodeCpiMetas u.mem (L.call.inv u).metasPtr (L.call.inv u).metasLen.toNat =
        [expectedCpiMeta q.mint 1 0, expectedCpiMeta q.dest 1 0, expectedCpiMeta q.auth 0 1] := by
      simpa [L, SignedMint.layout, metasFirstLayout, SignedMint.entries, expectedCpiMetasList] using
        wire.metas
    have hW0 : cpiCalleeIsWritable u.mem (L.call.inv u) 0 mInfo = true := by
      unfold cpiCalleeIsWritable
      have h1_4 := hI4.1
      have h2_4 := hI4.2.1
      have hCP0 : (cpiCallerPrivileges (L.call.inv u).callerSlotPrivileges u.mem mInfo).2 = true := by
        have hPin := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi
          (s0 := SignedMint.prepared q mid b) (sPrep := u)
          (acc := q.mint) (info := mInfo) rfl rfl
          (by
            dsimp only [q]
            omega)
          (by
            dsimp only [q]
            omega)
          (fun x hx => wire.above x (by
            rw [hPrepSp.1]
            omega))
        change (cpiCallerPrivileges u.callerSlotPrivileges u.mem mInfo).2 = true
        rw [wire.privileges, hPin]
        exact hWrt4
      rw [hMetasEq]
      simp only [hCP0, Bool.not_true, hL3, show ((3 : UInt64) == 0) = false by decide,
        beq_false_of_ne hMNe, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hK : mInfo.keyPtr = q.mint.keyPtr := rfl
      rw [hK]
      simp only [expectedCpiMeta, List.getElem?_cons_zero, List.any_cons, memEq32_self,
        show ((1 : UInt8) != 0) = true by decide, Bool.true_and, Bool.true_or]
    have hW1 : cpiCalleeIsWritable u.mem (L.call.inv u) 1 dInfo = true := by
      unfold cpiCalleeIsWritable
      have h1_5 := hI5.1
      have h2_5 := hI5.2.1
      have hCP1 : (cpiCallerPrivileges (L.call.inv u).callerSlotPrivileges u.mem dInfo).2 = true := by
        have hPin := SplTokenSpecs.cpiCallerPrivileges_eq_accCaller_hi
          (s0 := SignedMint.prepared q mid b) (sPrep := u)
          (acc := q.dest) (info := dInfo) rfl rfl
          (by
            dsimp only [q]
            omega)
          (by
            dsimp only [q]
            omega)
          (fun x hx => wire.above x (by
            rw [hPrepSp.1]
            omega))
        change (cpiCallerPrivileges u.callerSlotPrivileges u.mem dInfo).2 = true
        rw [wire.privileges, hPin]
        exact hWrt5
      rw [hMetasEq]
      simp only [hCP1, Bool.not_true, hL3, show ((3 : UInt64) == 0) = false by decide,
        beq_false_of_ne hMNe, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      have hK : dInfo.keyPtr = q.dest.keyPtr := rfl
      rw [hK]
      simp only [expectedCpiMeta, List.getElem?_cons_succ, List.getElem?_cons_zero, List.any_cons,
        memEq32_self, show ((1 : UInt8) != 0) = true by decide, Bool.true_and, Bool.or_true,
        Bool.true_or]
    have hS2' : cpiCalleeIsSigner u.mem (L.call.inv u) 2 aInfo = true :=
      (cpiCalleeIsSigner_of_expected (s0 := SignedMint.prepared q mid b)
        (by
          rw [hL3]
          decide) hMNe (Or.inr hSigned)
        (by
          rw [hMetasEq]
          rfl)
        (by decide)).1
    have hOwnU (j : Nat) (hj : j < 8)
        (hClean : (ms[j]'(by omega)).key ≠ pool.key ∧ (ms[j]'(by omega)).key ≠ chk.key)
        (hOwn : (c.acctOrEmpty (ms[j]'(by omega)).key).owner = splTokenProgId) :
        memEq32 u.mem (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j))
          (L.call.inv u).progKeyPtr = true := by
      rw [memEq32_iff_readPubkey, wire.programPtr]
      have hIj := serializeTx_slot_info c ms sg ix pid S.bounds (j := j) (by omega)
        (nonDup_of_local S (j := j) (by omega))
      have h1j := hIj.1
      have h2j := hIj.2.1
      have h40O : ABI.accOwnerOffset.toNat = 40 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hOp : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 40 := MathAuto.toNat_add_eq (by omega)
      have hOj : readPubkey u (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)) =
          splTokenProgId :=
        (readPubkey_eq_of_memEqRange (by
          rw [hOp]
          omega) fun x hx => by
          unfold inSpan at hx
          rw [hOp] at hx
          exact hUSlotEq j hj hClean x ⟨by omega, by omega⟩).trans
          (hIj.2.2.2.2.1.trans hOwn)
      exact hOj.trans ((hSlotKeyU 7 (by decide) hClean7).trans hTokEq).symm
    have hMOwnU : memEq32 u.mem mInfo.ownerPtr (L.call.inv u).progKeyPtr = true :=
      hOwnU 4 (by decide) hClean4 hMintOwn
    have hDOwnU : memEq32 u.mem dInfo.ownerPtr (L.call.inv u).progKeyPtr = true :=
      hOwnU 5 (by decide) hClean5 hDestOwn
    have hSlotLenPrep (j : Nat) (hj : j < 8) :
        (SignedMint.prepared q mid b).readU64
          (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) =
          UInt64.ofNat (c.acctOrEmpty (ms[j]'(by omega)).key).data.size := by
      have hE := hPrepValid.slotsValid j (by
        rw [txAccSpecs_length]
        omega)
      have hnd := nonDup_of_local S (j := j) (by omega)
      have hndS : ((txAccSpecs c ms sg)[j]'(by
          rw [txAccSpecs_length]
          omega)).isDup = false := hnd
      unfold ValidAccSlot at hE
      rw [hndS] at hE
      simp only [Bool.false_eq_true, ↓reduceIte] at hE
      have hFj := txAccSpecs_nonDup_fields c ms sg (j := j) (by omega) hnd
      exact hE.2.2.2.2.2.2.2.1.trans hFj.2.2.2.2.2.2
    have hMintLenU : mInfo.dataLen = 82 := by
      change (SignedMint.prepared q mid b).readU64 (q.mint + ABI.accDataLenOffset) = 82
      rw [hSlotLenPrep 4 (by decide)]
      dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hMintSz]
      rfl
    have hDestLenU : dInfo.dataLen = 165 := by
      change (SignedMint.prepared q mid b).readU64 (q.dest + ABI.accDataLenOffset) = 165
      rw [hSlotLenPrep 5 (by decide)]
      dsimp only [ms, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hDestSz]
      rfl
    have hdp4 : (AccountView.dataPtr q.mint).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4).toNat + 88 :=
      dataPtr_toNat_eq pid S.bounds (j := 4) (by omega)
        (nonDup_of_local S (j := 4) (by omega))
    have hdp5 : (AccountView.dataPtr q.dest).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5).toNat + 88 :=
      dataPtr_toNat_eq pid S.bounds (j := 5) (by omega)
        (nonDup_of_local S (j := 5) (by omega))
    have hU4 := hI4.1
    have hU4b := hI4.2.1
    have hU5 := hI5.1
    have hU5b := hI5.2.1
    have hMDataSz : (c.acctOrEmpty (ms[4]'(by omega)).key).data.size = 82 := hMintSz
    have hDDataSz : (c.acctOrEmpty (ms[5]'(by omega)).key).data.size = 165 := hDestSz
    have hMDataSz' : (c.acctOrEmpty ((cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth ::
        tokProg :: rest)[4]'(by omega)).key).data.size = 82 := hMintSz
    have hDDataSz' : (c.acctOrEmpty ((cfg :: pool :: chk :: owner :: mint :: destTok :: incAuth ::
        tokProg :: rest)[5]'(by omega)).key).data.size = 165 := hDestSz
    have hMDP : mInfo.dataPtr = AccountView.dataPtr q.mint := rfl
    have hDDP : dInfo.dataPtr = AccountView.dataPtr q.dest := rfl
    have hMDataU (x : Ptr) (hx1 : (AccountView.dataPtr q.mint).toNat ≤ x.toNat)
        (hx2 : x.toNat < (AccountView.dataPtr q.mint).toNat + 82) : u.mem x = s0.mem x :=
      hUSlotEq 4 (by decide) hClean4 x ⟨by omega, by omega⟩
    have hDDataU (x : Ptr) (hx1 : (AccountView.dataPtr q.dest).toNat ≤ x.toNat)
        (hx2 : x.toNat < (AccountView.dataPtr q.dest).toNat + 165) : u.mem x = s0.mem x :=
      hUSlotEq 5 (by decide) hClean5 x ⟨by omega, by omega⟩
    have hBM4 := bytesMatch_pre S (j := 4) (by omega)
    have hBM5 := bytesMatch_pre S (j := 5) (by omega)
    have hMInitU : u.mem (mInfo.dataPtr + 45) = 1 := by
      rw [hMDP]
      have h45 : (45 : UInt64).toNat = 45 := rfl
      have hA : (AccountView.dataPtr q.mint + 45).toNat = (AccountView.dataPtr q.mint).toNat + 45 :=
        MathAuto.toNat_add_eq (by omega)
      exact (hMDataU _ (by omega) (by omega)).trans ((hBM4.r8 45 (by omega)).symm.trans hMintInit)
    have hDInitU : u.mem (dInfo.dataPtr + 108) = 1 := by
      rw [hDDP]
      have h108 : (108 : UInt64).toNat = 108 := rfl
      have hA : (AccountView.dataPtr q.dest + 108).toNat =
          (AccountView.dataPtr q.dest).toNat + 108 := MathAuto.toNat_add_eq (by omega)
      exact (hDDataU _ (by omega) (by omega)).trans ((hBM5.r8 108 (by omega)).symm.trans hDestInit)
    have hMAuthOptU : memReadU32 u.mem mInfo.dataPtr = 1 := by
      rw [hMDP]
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have hEq : u.readU32 (AccountView.dataPtr q.mint) = s0.readU32 (AccountView.dataPtr q.mint) :=
        readU32_eq_of_mem_eq_outside (W := fun y => ¬ inSpan (AccountView.dataPtr q.mint) 4 y)
          (by omega)
          (fun y hy => hMDataU y (Classical.not_not.mp hy).1 (by
            have := (Classical.not_not.mp hy).2
            omega))
          (fun _ hin hnot => hnot hin)
      have hR := hBM4.r32 0 (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hR
      exact hEq.trans (hR.symm.trans hMintAuthOpt)
    have hMAuthU : memEq32 u.mem (mInfo.dataPtr + 4) aInfo.keyPtr = true := by
      rw [hMDP, memEq32_iff_readPubkey]
      have h4 : (4 : UInt64).toNat = 4 := rfl
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hA : (AccountView.dataPtr q.mint + 4).toNat = (AccountView.dataPtr q.mint).toNat + 4 :=
        MathAuto.toNat_add_eq (by omega)
      have hEq : readPubkey u (AccountView.dataPtr q.mint + 4) =
          readPubkey s0 (AccountView.dataPtr q.mint + 4) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          exact hMDataU x (by omega) (by omega)
      have hR := hBM4.rPk 4 (by omega)
      have hK6 := hSlotKeyU 6 (by decide) hClean6
      exact (hEq.trans (hR.symm.trans hMintAuth)).trans hK6.symm
    have hDMintU : memEq32 u.mem dInfo.dataPtr mInfo.keyPtr = true := by
      rw [hDDP, memEq32_iff_readPubkey]
      have h32 : (32 : UInt64).toNat = 32 := rfl
      have hEq : readPubkey u (AccountView.dataPtr q.dest) =
          readPubkey s0 (AccountView.dataPtr q.dest) :=
        readPubkey_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          exact hDDataU x (by omega) (by omega)
      have hR := hBM5.rPk 0 (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at hR
      have hK4 := hSlotKeyU 4 (by decide) hClean4
      exact (hEq.trans (hR.symm.trans hDestMint)).trans hK4.symm
    have hSupU : u.readU64 (mInfo.dataPtr + 36) = splMintSupply (c.acctOrEmpty mint.key) := by
      rw [hMDP]
      have h36 : (36 : UInt64).toNat = 36 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hA : (AccountView.dataPtr q.mint + 36).toNat = (AccountView.dataPtr q.mint).toNat + 36 :=
        MathAuto.toNat_add_eq (by omega)
      have hEq : u.readU64 (AccountView.dataPtr q.mint + 36) =
          s0.readU64 (AccountView.dataPtr q.mint + 36) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          exact hMDataU x (by omega) (by omega)
      exact hEq.trans (hBM4.r64 36 (by omega)).symm
    have hBalU : u.readU64 (dInfo.dataPtr + 64) = (c.acctOrEmpty destTok.key).splAmount := by
      rw [hDDP]
      have h64 : (64 : UInt64).toNat = 64 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hA : (AccountView.dataPtr q.dest + 64).toNat = (AccountView.dataPtr q.dest).toNat + 64 :=
        MathAuto.toNat_add_eq (by omega)
      have hEq : u.readU64 (AccountView.dataPtr q.dest + 64) =
          s0.readU64 (AccountView.dataPtr q.dest + 64) :=
        readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          exact hDDataU x (by omega) (by omega)
      exact hEq.trans (hBM5.r64 64 (by omega)).symm
    have hDLen9 : (L.call.inv u).dataLen ≥ 9 := by
      have hL : (L.call.inv u).dataLen = 9 := wire.dataLen
      rw [hL]
      decide
    have hBytes' : u.mem (L.call.inv u).dataPtr ::
        memReadBytes u.mem ((L.call.inv u).dataPtr + 1) 8 = 7 :: u64ToLeBytes payout := hBytes
    rw [memReadBytes_8_eq_u64ToLeBytes] at hBytes'
    obtain ⟨hOp7, hAmtB⟩ := List.cons.inj hBytes'
    have hAmtU : memReadU64 u.mem ((L.call.inv u).dataPtr + 1) = payout :=
      u64ToLeBytes_injective hAmtB
    have hCallOk := mintTo_handler_succeeds hIsTok hDLen9 hOp7 hRes
      hW0 hW1 hS2' hMOwnU hDOwnU hMintLenU hDestLenU hMInitU hMAuthOptU hMAuthU hDInitU hDMintU
      (by
        change (u.readU64 (mInfo.dataPtr + 36)).toNat +
          (memReadU64 u.mem ((L.call.inv u).dataPtr + 1)).toNat < 2 ^ 64
        rw [hSupU, hAmtU]
        exact hSupNoOv)
      (by
        change (u.readU64 (dInfo.dataPtr + 64)).toNat +
          (memReadU64 u.mem ((L.call.inv u).dataPtr + 1)).toNat < 2 ^ 64
        rw [hBalU, hAmtU]
        exact hBalNoOv)
    rw [hAmtU] at hCallOk
    let prop := SignedMint.update u mInfo dInfo payout
    have h36 : (36 : UInt64).toNat = 36 := rfl
    have h64 : (64 : UInt64).toNat = 64 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hM36 : (mInfo.dataPtr + 36).toNat = (AccountView.dataPtr q.mint).toNat + 36 := by
      rw [hMDP]
      exact MathAuto.toNat_add_eq (by omega)
    have hD64 : (dInfo.dataPtr + 64).toNat = (AccountView.dataPtr q.dest).toNat + 64 := by
      rw [hDDP]
      exact MathAuto.toNat_add_eq (by omega)
    have hPropStack : ∀ x, x.toNat < STACK_MEM_HI.toNat → prop x = u.mem x := by
      intro x hx
      unfold prop SignedMint.update
      have hNotD : ¬ inSpan (dInfo.dataPtr + 64) 8 x := fun hIn => by
        unfold inSpan at hIn
        omega
      have hNotM : ¬ inSpan (mInfo.dataPtr + 36) 8 x := fun hIn => by
        unfold inSpan at hIn
        omega
      let vM := memReadU64 u.mem (mInfo.dataPtr + 36) + payout
      let vD := memReadU64 u.mem (dInfo.dataPtr + 64) + payout
      exact (memWriteU64_outside _ (dInfo.dataPtr + 64) x vD (by omega) hNotD).trans
        (memWriteU64_outside u.mem (mInfo.dataPtr + 36) x vM (by omega) hNotM)
    have hDL : cpiDataLensValid u.mem prop (L.call.inv u)
        (cpiActiveInfos u.mem (L.call.inv u)) = true := by
      unfold cpiDataLensValid
      rw [List.all_eq_true]
      intro info hMem
      have hIn : info ∈ (L.call.inv u).infos := cpiActiveInfos_mem hMem
      have hInfoField : memReadU64 u.mem (info.infoPtr + 16) = info.dataLen :=
        decodeCpiInfos_dataLen u.mem L.call.infosLen.toNat L.call.infosPtr info hIn
      rw [hInfosEq] at hIn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
      have hB88 : (b - 272 + 88).toNat = (b - 272).toNat + 88 := u64_add_toNat_noWrap (by omega)
      have hB144 : (b - 272 + 88 + 56).toNat = (b - 272).toNat + 88 + 56 := by
        rw [u64_add_toNat_noWrap (by omega), hB88, h56]
      have hB200 : (b - 272 + 88 + 56 + 56).toNat = (b - 272).toNat + 88 + 56 + 56 := by
        rw [u64_add_toNat_noWrap (by omega), hB144, h56]
      have hStackInfo : info.infoPtr.toNat + 24 ≤ STACK_MEM_HI.toNat := by
        rcases hIn with rfl | rfl | rfl
        · change (b - 272 + 88).toNat + 24 ≤ _
          omega
        · change (b - 272 + 88 + 56).toNat + 24 ≤ _
          omega
        · change (b - 272 + 88 + 56 + 56).toNat + 24 ≤ _
          omega
      have hLenEq : memReadU64 prop (info.infoPtr + 16) = memReadU64 u.mem (info.infoPtr + 16) := by
        have h16Off : (16 : UInt64).toNat = 16 := rfl
        have h16 : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 :=
          u64_add_toNat_noWrap (by omega)
        refine CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => hPropStack _ ?_
        have hK : (info.infoPtr + 16 + UInt64.ofNat k).toNat = info.infoPtr.toNat + 16 + k := by
          rw [u64_add_toNat_noWrap (by
              rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
              omega),
            h16, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      have hDisj (j : Nat) (hj : j < 8) :
          memReadU64 prop (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j +
            ABI.accLamportsOffset + 8) =
          memReadU64 u.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j +
            ABI.accLamportsOffset + 8) := by
        have hIj := serializeTx_slot_info c ms sg ix pid S.bounds (j := j) (by omega)
          (nonDup_of_local S (j := j) (by omega))
        have h1j := hIj.1
        have h2j := hIj.2.1
        have h80Off : (80 : UInt64).toNat = 80 := rfl
        have hL8 : (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j +
            ABI.accLamportsOffset + 8).toNat =
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 80 := by
          rw [u64_add_assoc, show (ABI.accLamportsOffset : UInt64) + 8 = 80 from rfl,
            u64_add_toNat_noWrap (by omega), h80Off]
        refine CpiCommitAuto.memReadU64_eq_of_8bytes fun k hk => by
          let x := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accLamportsOffset + 8 +
            UInt64.ofNat k
          have hxNat : x.toNat = (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j).toNat + 80 + k := by
            dsimp only [x]
            rw [u64_add_toNat_noWrap (by
                rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
                omega),
              hL8, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
          have hInJ : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
              (c.acctOrEmpty (ms[j]'(by omega)).key).data.size x := ⟨by omega, by omega⟩
          have hNotM : ¬ inSpan (mInfo.dataPtr + 36) 8 x := fun hInM => by
            unfold inSpan at hInM
            by_cases hE4 : j = 4
            · subst hE4
              omega
            · have hIn4 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 4)
                  (c.acctOrEmpty (ms[4]'(by omega)).key).data.size x := ⟨by omega, by omega⟩
              exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds (i := 4) (j := j)
                (by omega) (by omega) (Ne.symm hE4) (nonDup_of_local S (j := 4) (by omega))
                (nonDup_of_local S (j := j) (by omega)) hInJ hIn4
          have hNotD : ¬ inSpan (dInfo.dataPtr + 64) 8 x := fun hInD => by
            unfold inSpan at hInD
            by_cases hE5 : j = 5
            · subst hE5
              omega
            · have hIn5 : inSlotFull (accPtr ACC_MEM_LO (txAccSpecs c ms sg) 5)
                  (c.acctOrEmpty (ms[5]'(by omega)).key).data.size x := ⟨by omega, by omega⟩
              exact inSlotFull_disjoint_of_ne c ms sg ix pid S.bounds (i := 5) (j := j)
                (by omega) (by omega) (Ne.symm hE5) (nonDup_of_local S (j := 5) (by omega))
                (nonDup_of_local S (j := j) (by omega)) hInJ hIn5
          unfold prop SignedMint.update
          let vM := memReadU64 u.mem (mInfo.dataPtr + 36) + payout
          let vD := memReadU64 u.mem (dInfo.dataPtr + 64) + payout
          exact (memWriteU64_outside _ (dInfo.dataPtr + 64) x vD (by omega) hNotD).trans
            (memWriteU64_outside u.mem (mInfo.dataPtr + 36) x vM (by omega) hNotM)
      have hOrig (j : Nat) (hj : j < 8) :
          memReadU64 u.mem (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j +
            ABI.accLamportsOffset + 8) =
          (SignedMint.prepared q mid b).readU64
            (accPtr ACC_MEM_LO (txAccSpecs c ms sg) j + ABI.accDataLenOffset) := by
        have hIj := serializeTx_slot_info c ms sg ix pid S.bounds (j := j) (by omega)
          (nonDup_of_local S (j := j) (by omega))
        have h1j := hIj.1
        have h2j := hIj.2.1
        rw [u64_add_assoc, show (ABI.accLamportsOffset : UInt64) + 8 = ABI.accDataLenOffset from rfl]
        have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
        have h80 := u64_add_toNat_noWrap (a := accPtr ACC_MEM_LO (txAccSpecs c ms sg) j)
          (b := ABI.accDataLenOffset) (by omega)
        refine readU64_eq_of_memEqRange (by omega) fun x hx => by
          unfold inSpan at hx
          exact wire.above x (by
            rw [hPrepSp.1]
            omega)
      have hFinish (hOrigEq : memReadU64 u.mem (info.lamportsPtr + 8) = info.dataLen)
          (hPropEq : memReadU64 prop (info.lamportsPtr + 8) =
            memReadU64 u.mem (info.lamportsPtr + 8))
          (hLeMax : info.dataLen.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat) :
          (if !cpiMetaAllowsWrite u.mem (L.call.inv u) info ||
              !memEq32 u.mem info.ownerPtr (L.call.inv u).progKeyPtr then true
           else
             let newInfoLen := memReadU64 prop (info.infoPtr + 16)
             let newSlotLen := memReadU64 prop (info.lamportsPtr + 8)
             (info.dataLen == memReadU64 u.mem (info.lamportsPtr + 8)) &&
             (info.dataLen ≤ MAX_ACCOUNT_DATA_LEN) &&
             (newInfoLen == newSlotLen) &&
             (newInfoLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) &&
             (newInfoLen ≤ MAX_ACCOUNT_DATA_LEN)) = true := by
        split
        · rfl
        · dsimp only
          rw [hLenEq, hInfoField, hPropEq, hOrigEq]
          have hLe : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := UInt64.le_iff_toNat_le.mpr hLeMax
          have hInc : info.dataLen.toNat ≤ info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat :=
            Nat.le_add_right _ _
          simp [hLe, hInc]
      rcases hIn with rfl | rfl | rfl
      · exact hFinish (hOrig 4 (by decide)) (hDisj 4 (by decide)) (by
          rw [hMintLenU]
          decide)
      · exact hFinish (hOrig 5 (by decide)) (hDisj 5 (by decide)) (by
          rw [hDestLenU]
          decide)
      · refine hFinish (hOrig 6 (by decide)) (hDisj 6 (by decide)) ?_
        change ((SignedMint.prepared q mid b).readU64 (q.auth + ABI.accDataLenOffset)).toNat ≤ _
        rw [hSlotLenPrep 6 (by decide)]
        have hSz6 := S.sizes (ms[6]'(by omega)) (List.getElem_mem (by omega))
        have hMaxEq : MAX_ACCOUNT_DATA_LEN.toNat = MAX_PERMITTED_DATA_LENGTH := by decide
        have hLt64 : (c.acctOrEmpty (ms[6]'(by omega)).key).data.size < 2 ^ 64 := by
          have hM : MAX_PERMITTED_DATA_LENGTH < 2 ^ 64 := by decide
          omega
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64, hMaxEq]
        exact hSz6
    have hBud := CpiMarshalForward.budget_of_stackPreserved wire prop
      (by
        rw [hPrepSp.2.1, hMidCpi]
        exact hCallOk) hDL (by
        rw [hSc.txAlloc.symm.trans hTxU, hMidTx]
        change (0 : UInt64) ≤ MAX_TX_DATA_ALLOC
        decide) hPropStack
    obtain ⟨prop', hDL', hCall', hUsed⟩ := hBud
    have hModeDirect : cpiModeOf u (L.call.inv u) = .direct := by
      unfold cpiModeOf
      simp [hLinkedNil]
    exact ⟨prop', hDL', hCall', (fun hMode => by
      dsimp only [L, q, b] at hModeDirect
      rw [hModeDirect] at hMode
      cases hMode), hUsed⟩
  obtain ⟨t, hSys, _⟩ := CpiMarshalForward.of_wire_forward (reserve := 272) (err := id) wire
    (by
      rw [hPrepSp.1]
      omega) hSc.sp hSc.slot hSc.txAlloc
    ⟨by
      rw [hPrepSp.1]
      change b.toNat - 272 ≤ (b - 272).toNat
      omega,
     by
      rw [hPrepSp.1]
      change (b - 272).toNat ≤ b.toNat
      omega⟩
    hIxNz hMetasNz hInfosNz hSeedsValid hFlagsInv
    (by simp [SignedMint.layout, metasFirstLayout, SignedMint.entries])
    (by simp [SignedMint.layout, metasFirstLayout, SignedMint.views])
    hEntryWin hAccWin hViewsNodup
    (fun e he => by
      simp only [SignedMint.layout, metasFirstLayout, SignedMint.entries, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · refine ⟨q.mint, by simp [SignedMint.layout, metasFirstLayout, SignedMint.views], rfl,
          hConsistent 4 (by decide) true (fun _ => by simpa [ms] using hMintExec),
          fun _ => hWrt4, fun h => False.elim (h rfl)⟩
      · refine ⟨q.dest, by simp [SignedMint.layout, metasFirstLayout, SignedMint.views], rfl,
          hConsistent 5 (by decide) true (fun _ => by simpa [ms] using hDestExec),
          fun _ => hWrt5, fun h => False.elim (h rfl)⟩
      · refine ⟨q.auth, by simp [SignedMint.layout, metasFirstLayout, SignedMint.views], rfl,
          hConsistent 6 (by decide) false (fun h => by cases h),
          fun h => False.elim (h rfl), fun _ => Or.inr hSigned⟩)
    (fun h => by simp [hBaseNone] at h) hCallee
    (fun a ha => by
      simp only [SignedMint.layout, metasFirstLayout, SignedMint.views, q,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hCallerSlot 4 (by decide)
      · exact hCallerSlot 5 (by decide)
      · exact hCallerSlot 6 (by decide))
  have hDisp : Percolator.IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () t := by
    rw [dispatch_eq_of_opcode (op := 3) (opcodeInput_of_bounds S.bounds 3 (by omega) hTag)]
    change handleClaimEpoch ACC_MEM_LO s0 = .ok () t
    have hEq : handleClaimEpoch ACC_MEM_LO s0 =
        (claimPrefix ACC_MEM_LO >>= fun a =>
          tokenMintToSigned a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 TAG_INC_MINT
            a.2.2.2.2.2.1 a.2.2.2.2.2.2) s0 := rfl
    rw [hEq, bind_ok hPre]
    exact hStageEq.trans hSys
  exact incOk_iff_ok.mpr ⟨t, hDisp⟩

theorem op3_claimEpochForward_proved : Op3ClaimEpochForward := by
  intro c pid cfg pool chk owner mint destTok incAuth tokProg rest sg ix
    ms c0 p0 k0 m0 d0 payout S hLive hLen hTag hCfgOwn hCfgSz hCfgMag hPoolOwn hPoolSz hPoolMag
    hPoolWr hChkOwn hChkSz hChkMag hChkWr hOwnSg hTokKey hPoolCfg hPoolTgt hChkCfg hChkOwnK
    hCfgMint hMulNoOv hOpenNoOv hDue hLastEp hNotClm hScorePos hTotPos hCapPos hCapTerm hPayFit
    hMintedLe hMintWr hDestWr hMintOwn hMintSz hMintExec hDestOwn hDestSz hDestExec hMintInit
    hMintAuthOpt hMintAuth hDestInit hDestMint hPdaDer hPdaOff hSupNoOv hBalNoOv
  obtain ⟨payU, mid, hPre, hPayEq⟩ := claimPrefix_forward S hCfgOwn hCfgSz hCfgMag
    hPoolOwn hPoolSz hPoolMag hPoolWr hChkOwn hChkSz hChkMag hChkWr hOwnSg hTokKey
    hPoolCfg hPoolTgt hChkCfg hChkOwnK hCfgMint hMulNoOv hOpenNoOv hDue hLastEp hNotClm
    hScorePos hTotPos hCapPos hCapTerm hPayFit hMintedLe
  have hOk := op3_mint_forward S hLen hTag hMintWr hDestWr hMintOwn hMintSz hMintExec hDestOwn
    hDestSz hDestExec hMintInit hMintAuthOpt hMintAuth hDestInit hDestMint hPdaDer hPdaOff
    (by
      rw [hPayEq]
      exact hSupNoOv)
    (by
      rw [hPayEq]
      exact hBalNoOv) hPre
  have hUni := op3_claimEpoch_proved.1 c pid cfg pool chk owner mint destTok incAuth tokProg rest
    sg ix S hLive hLen hTag hOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hClaimed, hMintInc, hSupInc, hBalInc, hFr⟩ := hUni
  exact ⟨hOk, hClaimed, hMintInc, hSupInc, hBalInc, hFr⟩

theorem op3_claimEpochForward_nv_proved : Op3ClaimEpochForwardNV := by
  have hS : LocalTxSetup cOp3 msOp3 [incOwnerKey] ⟨#[3]⟩ incPid :=
    ⟨by decide +kernel, by decide, by decide, by decide⟩
  have hLive : IncLive cOp3 msOp3 := by
    intro k _ a ha
    have hPos : ∀ x ∈ ([cfgStd, mkPoolAcct 0 500 1_000 0, mkChkAcct 0 0 110 500,
        mkSplMintAcct 0, mkSplTokAcct incDestTokKey incMintKey incOwnerKey 0] : List ChainAcct),
        x.lamports ≠ 0 := by decide
    unfold cOp3 WitnessAuto.mkChain at ha
    dsimp only at ha
    exact hPos a (List.mem_of_find?_eq_some ha)
  have hPdaDer : pdaDerive (pda3SeedsBytes TAG_INC_MINT incCfgKey (cfgOf cOp3 incCfgKey).pdaBump)
      (pubkeyToBytes incPid) = pubkeyToBytes incAuthKey := by decide +kernel
  have hPdaOff : Ed25519.isOffCurveBytes (pubkeyToBytes incAuthKey) = true := by decide +kernel
  obtain ⟨hOk, hClm, hMint, hSupPost, hBalPost, _⟩ :=
    op3_claimEpochForward_proved cOp3 incPid ⟨incCfgKey, false⟩ ⟨incPoolKey, true⟩
      ⟨incChkKey, true⟩ ⟨incOwnerKey, false⟩ ⟨incMintKey, true⟩ ⟨incDestTokKey, true⟩
      ⟨incAuthKey, false⟩ ⟨splTokenProgId, false⟩ [] [incOwnerKey] ⟨#[3]⟩
      hS hLive (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
      (by decide) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      hPdaDer hPdaOff (by decide +kernel) (by decide +kernel)
  have hp0 : cOp3.accts incPoolKey = some (mkPoolAcct 0 500 1_000 0) := rfl
  have hm0 : cOp3.accts incMintKey = some (mkSplMintAcct 0) := rfl
  have hd0 : cOp3.accts incDestTokKey = some (mkSplTokAcct incDestTokKey incMintKey incOwnerKey 0) :=
    rfl
  have hm0E : cOp3.acctOrEmpty incMintKey = mkSplMintAcct 0 := by
    unfold Chain.acctOrEmpty
    rw [hm0]
  have hd0E : cOp3.acctOrEmpty incDestTokKey =
      mkSplTokAcct incDestTokKey incMintKey incOwnerKey 0 := by
    unfold Chain.acctOrEmpty
    rw [hd0]
  rw [hm0E] at hSupPost
  rw [hd0E] at hBalPost
  refine ⟨cOp3, incPid, incCfgKey, incPoolKey, incChkKey, incOwnerKey, incMintKey, incDestTokKey,
    incAuthKey, mkPoolAcct 0 500 1_000 0, mkSplMintAcct 0,
    mkSplTokAcct incDestTokKey incMintKey incOwnerKey 0,
    hS, hLive, hp0, hm0, hd0,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, hPdaDer, hPdaOff,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact hOk
  · exact hClm
  · dsimp only at hMint ⊢
    exact hMint
  · dsimp only at hSupPost ⊢
    exact hSupPost
  · dsimp only at hBalPost ⊢
    exact hBalPost

end Percolator.Incentives.Proofs
