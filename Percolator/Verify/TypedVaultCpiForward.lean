import LeanSVM.Verify.CheckedDispatch
import LeanSVM.Verify.CpiTrail
import LeanSVM.Verify.CpiStaging
import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.AbstractInsuranceSpecsModel
import Percolator.PercolatorVault

namespace Percolator.Verify.TypedVaultCpiForward

open LeanSVM LeanSVM.Verify CpiInvokeAuto TxCpiFrameAuto CpiTrail
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractInsuranceSpecs.Kit (CoreAccountTable)
open Percolator.Verify.TypedInsCpiForward (withdrawEntries withdrawRights)

private theorem traverse {s u : SvmState} {mp ip cur n : Ptr} {trail : List AccountView}
    (walk : Walk s cur trail) (count : trail.length = n.toNat) (limit : n ≤ MAX_LEGS)
    (mf : mp.toNat + 16 * trail.length ≤ STACK_MEM_HI.toNat)
    (inf : ip.toNat + 56 * trail.length ≤ STACK_MEM_HI.toNat)
    (above : MemStackOr s u (fun _ => False)) :
    (if n > 0 then appendTrailReadonlyLoop cur mp ip 0 n else pure ()) u = pairs mp ip trail u := by
  have guard (a : Ptr) (st : SvmState) (nd : st.mem a = ABI.nonDupMarker) :
      PercolatorVault.requireNonDup a st = .ok () st := by
    change SolanaM.require (st.mem a == ABI.nonDupMarker) _ st = _
    rw [nd]
    rfl
  let loop := fun a j => appendTrailReadonlyLoop a mp ip j n
  have step (a j) (lt : j < n) :
      loop a j = readonlyTrailStep PercolatorVault.requireNonDup mp ip n loop a j := by
    have small := UInt64.lt_trans (UInt64.lt_of_lt_of_le lt limit) (by decide : MAX_LEGS < 16)
    unfold loop
    rw [appendTrailReadonlyLoop, dite_eq_left small, ite_eq_left lt]
    rfl
  simpa only [UInt64.zero_mul, u64_add_0] using
    walk.run (i := 0) guard step (by simpa using count) (by simpa using mf) (by simpa using inf) above

open LeanSVM.Verify.CheckedDispatch (seq_ok)

variable {dex pfl auth dest mint vault token program : AccountView} {s : SvmState}
  {buf cur n : Ptr} {trail : List AccountView}

local notation "prefixViews" => [dex, pfl, auth, dest, mint, vault, token]
local notation "prefixMetas" => withdrawEntries dex pfl auth dest mint vault token
local notation "allViews" => prefixViews ++ trail
local notation "allMetas" => prefixMetas ++ trail.map (fun v => (v, (0 : UInt8), (0 : UInt8)))

private theorem stageTrail {u v t : SvmState}
    (bg : CpiScratchBudget s 1208 buf) (sc : CpiScratchFrame buf s.stackSp s u)
    (mems : ∀ a ∈ allViews, inAccMem a 88)
    (walk : Walk s cur trail) (count : trail.length = n.toNat) (limit : n ≤ MAX_LEGS)
    (metas : writeMetasList (buf + 40) allMetas u = .ok () v)
    (infos : writeInfosList (buf + 280) allViews v = .ok () t) :
    (do
      writeMetasList (buf + 40) prefixMetas
      writeInfosList (buf + 280) prefixViews
      if n > 0 then appendTrailReadonlyLoop cur (buf + 152) (buf + 672) 0 n) u = .ok () t := by
  have len : trail.length ≤ 8 := count ▸ UInt64.le_iff_toNat_le.mp limit
  have i := bg.off_toNat (k := 280) (by decide)
  have mt := bg.off_toNat (k := 152) (by decide)
  have it := bg.off_toNat (k := 672) (by decide)
  have high := bg.hi0 (w := 1208) (by decide)
  have ub := bg.room.2
  simp only [UInt64.reduceToNat] at i mt it
  have seven : (prefixViews).length = 7 := rfl
  have span : (buf + 280).toNat + 56 * (allViews).length ≤ STACK_MEM_HI.toNat := by
    rw [List.length_append, seven]
    omega
  have flip := interleave (p := buf + 152) (by omega) span mems
  have split : writeMetasList (buf + 40) allMetas =
      (writeMetasList (buf + 40) prefixMetas >>= fun _ =>
        writeMetasList (buf + 152) (trail.map fun a => (a, 0, 0))) := by
    simp only [withdrawEntries, List.cons_append, List.nil_append, writeMetasList, bind_assoc, pure_bind,
      u64_add_assoc, UInt64.reduceAdd]
  have run := seq_ok metas infos
  rw [split, bind_assoc, flip] at run
  obtain ⟨_, r, hm, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, w, hi, pairsOk⟩ := (bind_ok_iff ..).mp rest
  have sr := sc.step_writeMetasList (bg.fit (k := 40) (w := 16 * 7) (by decide)) hm
  have sw := sr.step_writeInfosList (bg.fit (k := 280) (w := 56 * 7) (by decide)) ub
    (fun a ha => AccWindow.of_inAccMem88 (mems a (List.mem_append_left _ ha))) hi
  have clean := stackOnly_of_memEqOutside (s := s) (s' := w)
    (fun x hx => sw.agreeAbove x (Nat.le_trans ub (Nat.not_lt.mp hx)))
  refine seq_ok hm (seq_ok hi ?_)
  rw [traverse walk count limit (by omega) (by omega) clean]
  simpa only [afterInfos, u64_add_assoc, UInt64.reduceAdd] using pairsOk

variable (buf dex pfl auth dest mint vault token trail) in
def layout : CpiBufLayout :=
  ⟨buf, buf + 40, buf + 280, allMetas, allViews, buf + 1136 + 56, 1⟩

local notation "packet" => layout dex pfl auth dest mint vault token buf trail

private theorem fits (bg : CpiScratchBudget s 1208 buf) (len : trail.length ≤ 8) :
    (packet).Fits buf (buf + 1120) ∧ (packet).Fits buf s.stackSp := by
  have m := bg.off_toNat (k := 40) (by decide)
  have i := bg.off_toNat (k := 280) (by decide)
  have d := bg.off_toNat (k := 1120) (by decide)
  have lim := bg.fit0 (w := 1208) (by decide)
  have hi := bg.room.2
  simp only [UInt64.reduceToNat] at m i d
  constructor
  all_goals
    refine ⟨⟨Nat.le_refl _, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, .inl ?_, .inl ?_, .inl ?_, ?_, ?_⟩
    all_goals
      try simp only [layout, withdrawEntries, List.length_append, List.length_cons, List.length_nil, List.length_map]
      omega

def invoke (call : CpiCallArgs) : SolanaM Unit := do
  let r ← sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen
  SolanaM.require (r == 0) r

variable {amount : UInt64} {seed : Ptr} {bump : UInt8}

private theorem prepare (bg : CpiScratchBudget s 1208 buf)
    (table : CoreAccountTable s s.stackSp dex pfl auth dest mint vault token)
    (mems : ∀ a ∈ allViews, inAccMem a 88)
    (walk : Walk s cur trail) (count : trail.length = n.toNat) (limit : n ≤ MAX_LEGS) :
    ∃ u, cpiVaultTransfer7 program s.stackSp IxOp.withdrawCollateral amount seed bump 1 cur n s =
      invoke (packet).call u ∧
      CpiInvokeSpec s u (packet).call program ⟨buf + 1120, 9⟩ allMetas allViews ∧
      memReadBytes u.mem ((packet).call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount ∧
      CpiStaging.CfgKept s u ∧ CpiScratchFrame buf s.stackSp s u ∧
      SplTokenSpecs.Pda3BufAt u (buf + 1136) TAG_PV_AUTH seed bump ∧
      ((packet).call.inv u).metasPtr = buf + 40 ∧
      cpiMetaFlagsValid u.mem ((packet).call.inv u).metasPtr ((packet).call.inv u).metasLen.toNat = true := by
  have len : trail.length ≤ 8 := count ▸ UInt64.le_iff_toNat_le.mp limit
  obtain ⟨alloc, _, sc⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl bg.room bg.bufNz bg.bufEq.symm
  obtain ⟨early, fit⟩ := fits (dex := dex) (pfl := pfl) (auth := auth) (dest := dest) (mint := mint)
    (vault := vault) (token := token) bg len
  have lm : (packet).entries.length = 7 + trail.length := by
    simp [layout, withdrawEntries]
    omega
  have lv : (packet).views.length = 7 + trail.length := by
    simp [layout]
    omega
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, _, scX, cfgX, metas, infos, hdr, bytes, _, flags⟩ :=
    CpiStaging.stageWord (L := packet) (km := 40) (ki := 280) (kd := 1120) program IxOp.withdrawCollateral amount
      bg fit mems rfl rfl rfl (by decide) (by
        simp only [lm, UInt64.reduceToNat]
        omega) (by
        simp only [lv, UInt64.reduceToNat]
        omega) (by decide)
  obtain ⟨_, op, frame, _⟩ := bg.op_u64_seq sc 1120 IxOp.withdrawCollateral amount (by decide)
  have f2 : CpiScratchFrame buf s.stackSp s s2 := (SvmStep.ok.inj (op.symm.trans hOp)).2 ▸ frame
  have hm := stageTrail bg f2 mems walk count limit hM hI
  let u := SvmStep.state (writePvPdaSeeds (buf + 1136) seed bump sX)
  have hs : CPI.writePdaSigner3 (buf + 1136) TAG_PV_AUTH seed bump sX = .ok (buf + 1136 + 56) u := rfl
  obtain ⟨_, _, _, _, _, _, pda, frame, cfg⟩ := CpiStaging.writePdaSigner3_ok_spec _ _ _ _ _ _ _
    (Nat.le_of_lt (bg.lim (by decide))) hs
  have fitS := bg.fit (k := 1136) (w := 72) (by decide)
  have frameU : CpiScratchFrame buf s.stackSp s u :=
    scX.step rfl rfl rfl rfl rfl rfl rfl frame fun _ hx => ⟨Nat.le_trans fitS.1 hx.1, Nat.lt_of_lt_of_le hx.2 fitS.2⟩
  have length : ([IxOp.withdrawCollateral] ++ u64ToLeBytes amount).length = 9 := rfl
  obtain ⟨ms, is, hd, bs, valid⟩ := CpiStaging.afterSeeds (L := packet) (program := program)
    (payload := [IxOp.withdrawCollateral] ++ u64ToLeBytes amount) (seeds := buf + 1136) (width := 72) early
    (by rw [length, bg.off_toNat (by decide), bg.off_toNat (by decide)]
        exact Nat.add_le_add_left (by decide : (1120 : UInt64).toNat + 9 ≤ (1136 : UInt64).toNat) _)
    frame metas infos hdr bytes (flags (by simp [layout, withdrawEntries]))
  have wire : CpiInvokeSpec s u (packet).call program ⟨buf + 1120, 9⟩ allMetas allViews :=
    CpiInvokeSpec.of_slices frameU ms is hd
  refine ⟨u, ?_, wire, wire.bytes_of_ready_len bs length, cfg.trans cfgX, frameU, pda, hd.2.2.1, valid⟩
  unfold cpiVaultTransfer7
  have check := require_succeeds _ PErr.invalidParams s (decide_eq_true limit)
  have l64 {α : Type} (p o : Ptr) (f : UInt64 → SolanaM α) (st : SvmState) :
      (loadU64 p o >>= f) st = f (st.readU64 (p + o)) st := rfl
  rw [CheckedDispatch.bind_ok check, l64, table.1, l64, table.2.1, l64, table.2.2.1, l64, table.2.2.2.1,
    l64, table.2.2.2.2.1, l64, table.2.2.2.2.2.1, l64, table.2.2.2.2.2.2, CheckedDispatch.bind_ok alloc]
  have num : UInt64.ofNat (7 + trail.length) = 7 + n := by
    rw [count, UInt64.ofNat_add, UInt64.ofNat_toNat]
    rfl
  have run := CheckedDispatch.bind_ok (f := fun _ => writePvPdaSeeds (buf + 1136) seed bump >>=
    fun g => sysInvokeSignedC buf (buf + 280) (7 + n) g 1 >>= fun rc => SolanaM.require (rc == 0) rc)
    (seq_ok hOp (seq_ok hm hX))
  by_cases active : n > 0
  all_goals
    simp only [lm, num, withdrawEntries, writeMetasList, writeInfosList, bind_assoc, pure_bind,
      u64_add_assoc, UInt64.reduceAdd, active, ite_true, ite_false] at run
    simp only [u64_add_assoc, UInt64.reduceAdd, invoke, CpiBufLayout.call, lv, num, active, ite_true, ite_false]
    exact run.trans rfl

private theorem signer {u : SvmState} (bg : CpiScratchBudget s 1208 buf)
    (sc : CpiScratchFrame buf s.stackSp s u) (pid : s.callerProgramId.length = 32)
    (key : inAccMem seed 32) (win : inAccMem auth 88)
    (pda : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s seed) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth)) (curve : ConcreteIsOffCurvePda (accKey s auth))
    (wrote : SplTokenSpecs.Pda3BufAt u (buf + 1136) TAG_PV_AUTH seed bump) :
    cpiSignedBySeeds u.mem u.callerProgramId auth.keyPtr (buf + 1136 + 56) 1 = true := by
  have off := bg.off_toNat (k := 1104) (by decide)
  have upper := bg.hi (k := 1104) (w := 104) (by decide)
  obtain ⟨t, b, a0, a1, a2, a3, a4, a5, a6, a7⟩ := wrote
  have signed := ConstructiveAuto.pda3_signedBySeeds_ok s u u seed auth TAG_PV_AUTH bump (buf + 1104)
    pid sc.caller (off.symm ▸ Nat.add_pos_right _ (by decide : 0 < (1104 : UInt64).toNat))
    upper key.1 (Nat.le_of_lt key.2) win.1 win.2
    (fun _ _ => rfl) (fun x h => sc.agreeAbove x (Nat.le_trans bg.room.2 h))
  simp only [u64_add_assoc, UInt64.reduceAdd, u64_add_0] at signed t b a0 a1 a2 a3 a4 a5 a6 a7 ⊢
  exact signed t b a0 a1 a2 a3 a4 a5 a6 a7 pda curve

variable (dex pfl auth dest mint vault token s trail seed bump) in
structure Accounts : Prop where
  mems : ∀ a ∈ allViews, inAccMem a 88
  caller : ∀ a ∈ allViews, CallerAccount s a
  distinct : (List.map (accKey s) allViews).Nodup
  slots : ∀ e ∈ allMetas, AgaveAuto.CallerSlotConsistent s e.1 (e.2.1 != 0)
  writable : ∀ a ∈ [dex, pfl, dest, vault], SplTokenSpecs.accCallerWritable s a = true
  pid : s.callerProgramId.length = 32
  key : inAccMem seed 32
  pda : pdaDerive (pda3SeedsBytes TAG_PV_AUTH (readPubkey s seed) bump) s.callerProgramId =
    pubkeyToBytes (accKey s auth)
  curve : ConcreteIsOffCurvePda (accKey s auth)
  base : s.cpiBaselineMem = none

/-- The nested call is the only remaining execution condition for the signed vault withdrawal.
    The optional market views are walked in order and marshalled read-only. -/
theorem transfer (bg : CpiScratchBudget s 1208 buf)
    (table : CoreAccountTable s s.stackSp dex pfl auth dest mint vault token)
    (acc : Accounts dex pfl auth dest mint vault token s trail seed bump)
    (walk : Walk s cur trail) (count : trail.length = n.toNat) (limit : n ≤ MAX_LEGS) :
    ∃ u, CpiInvokeSpec s u (packet).call program ⟨buf + 1120, 9⟩ allMetas allViews ∧
      memReadBytes u.mem ((packet).call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount ∧
      CpiStaging.CfgKept s u ∧ u.txDataAllocated = s.txDataAllocated ∧ u.slot = s.slot ∧
      (Admitted s u (packet).call → ∃ t,
        cpiVaultTransfer7 program s.stackSp IxOp.withdrawCollateral amount seed bump 1 cur n s = .ok () t ∧
        CpiForwardSpec s u t (packet).call program ⟨buf + 1120, 9⟩ allMetas allViews 1208) := by
  obtain ⟨u, run, wire, data, cfg, sc, wrote, ptr, flags⟩ :=
    prepare (program := program) (amount := amount) (seed := seed) (bump := bump) bg table acc.mems walk count limit
  refine ⟨u, wire, data, cfg, sc.txAlloc, sc.slot, fun ready => ?_⟩
  have signed := signer bg sc acc.pid acc.key (acc.mems auth (by simp)) acc.pda acc.curve wrote
  obtain ⟨_, fit⟩ := fits (dex := dex) (pfl := pfl) (auth := auth) (dest := dest) (mint := mint)
    (vault := vault) (token := token) bg (show trail.length ≤ 8 from count ▸ UInt64.le_iff_toNat_le.mp limit)
  rw [run]
  refine CpiStaging.signed_one (auth := auth) bg fit sc wire ptr rfl signed flags ?_
    acc.mems acc.caller acc.distinct acc.slots ?_ (cfg.1.trans acc.base) ready
  · simp [layout, withdrawEntries, List.map_map, Function.comp_def]
  · intro e he
    rcases List.mem_append.mp he with fixed | extra
    · exact withdrawRights acc.writable e fixed
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp extra
    simp

end Percolator.Verify.TypedVaultCpiForward
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultCpiForward."
