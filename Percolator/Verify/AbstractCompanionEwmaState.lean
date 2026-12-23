import Percolator.Verify.AbstractCompanionEwmaCrank
import Percolator.Verify.TypedReduceOnlyAdmission
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractCompanionEwmaState
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open LeanSVM.CPI LeanSVM.Math Percolator EwmaOracle EwoOff MktOff OracleAdapter
open TypedEwmaAndOcoSpecs AbstractCompanionEwmaCrank
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)

private theorem mulDiv64_above {a b denom q : UInt64} {s s' : SvmState}
    (hsp : 8 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : mulDiv64 a b denom s = .ok q s') :
    s.stackSp.toNat - 8 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  obtain ⟨_, _, hSp', hMem⟩ := mulDiv64_ok_spec a b denom q s s' hsp h
  have hSub : (s.stackSp - 8).toNat = s.stackSp.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact UInt64.le_iff_toNat_le.mpr hsp
  refine ⟨?_, ?_, fun x hx => hMem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega)))⟩
  all_goals rcases hSp' with hEq | hEq
  all_goals rw [hEq]
  all_goals omega
private theorem getClock_above {r : UInt64 × UInt64} {s s' : SvmState}
    (hsp : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : getClockSlotAndTs s = .ok r s') :
    s.stackSp.toNat - 40 ≤ s'.stackSp.toNat ∧ s'.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold getClockSlotAndTs at h
  svm_symexec h
  unfold MathSpecs.StackStep at hstack
  refine ⟨by omega, by omega, fun x hx => hframe.mem x ?_⟩
  simp only [SymExec.WSpan, not_or]
  have := x.toNat_lt
  have := buf.toNat_lt
  omega
private theorem crankCand_above {d m mark last move now step raw next : UInt64} {empty conf : Bool} {s s' : SvmState}
    (hsp : 40 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : crankCandidate d m mark last move now step raw empty conf s = .ok next s') :
    ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → s'.mem x = s.mem x := by
  unfold crankCandidate at h
  svm_peel_branches h
  · exact fun _ _ => congrFun (congrArg SvmState.mem hpost) _
  · exact fun _ _ => congrFun (congrArg SvmState.mem hpost) _
  · unfold ewmaAfterHoursBanded TypedEwmaAndOcoSpecs.md at h
    obtain ⟨_, s1, h1, h⟩ := step_bind h
    obtain ⟨_, s2, h2, h⟩ := step_bind h
    obtain ⟨_, s3, h3, h⟩ := step_bind h
    obtain ⟨_, hhi1, hm1⟩ := mulDiv64_above (by omega) hHi h1
    obtain ⟨_, hhi2, hm2⟩ := mulDiv64_above (by omega) hhi1 h2
    cases h3
    split at h
    · cases h
      exact fun x hx => (hm2 x hx).trans (hm1 x hx)
    · obtain ⟨_, s4, h4, h⟩ := step_bind h
      cases h4
      obtain ⟨_, s5, h5, h⟩ := step_bind h
      cases h
      obtain ⟨_, _, hm5⟩ := mulDiv64_above (by omega) hhi2 h5
      exact fun x hx => (hm5 x hx).trans ((hm2 x hx).trans (hm1 x hx))
/-- End-to-end input-to-output frame for `handleCrank`: preserves `ahBandBps` and tracks `lastLivePrice`. -/
theorem ewmaOracle_crank_preserves_band_from_input {input : Ptr} {s t : SvmState}
    (hSp : 96 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : EwmaOracle.handleCrank input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (mkt live pda prog : AccountView) (now ts : UInt64)
    (clockState boundState beforeCpi afterCpi : SvmState) (maxStep next : UInt64),
    parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok mkt s ∧
    nextCursor mkt s = .ok live s ∧ nextCursor live s = .ok pda s ∧ nextCursor pda s = .ok prog s ∧
    getClockSlotAndTs s = .ok (now, ts) clockState ∧ let d := cfg.dataPtr
    let m := dataPtr mkt
    let mark := clockState.readU64 (m + markPrice)
    let last := clockState.readU64 (m + lastOracleSlot)
    let move := clockState.readU64 (m + maxMoveBps)
    let empty := clockState.readU64 (m + oiLong) == 0 && clockState.readU64 (m + oiShort) == 0 &&
      clockState.readU64 (m + rawBasisLong) == 0 && clockState.readU64 (m + rawBasisShort) == 0
    mulDiv64 mark move (if now == last + 1 && move > 1 then 2 * BPS_DEN else BPS_DEN)
      clockState = .ok maxStep boundState ∧
    cpiUpdateOracle cfg mkt pda prog next (boundState.readU8 (d + pdaBump)) beforeCpi = .ok () afterCpi ∧
    (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → beforeCpi.mem x = s.mem x) ∧
    if s.readU8 (d + state) == STATE_SETTLING then
      beforeCpi = boundState ∧
      next = computeSettleStepU64 mark (boundState.readU64 (d + settledPrice)) maxStep empty ∧
      (STACK_MEM_HI.toNat ≤ d.toNat → d.toNat + 376 ≤ 2 ^ 64 →
      (∀ x : UInt64, inSpan d 376 x → afterCpi.mem x = beforeCpi.mem x) →
      t.readU64 (d + ewmaPrice) = next ∧ t.readU64 (d + lastCrankSlot) = now ∧
      t.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) ∧
      t.readU64 (d + lastLivePrice) = s.readU64 (d + lastLivePrice))
    else
      ∃ rawP rawC ready confOk,
      parseOracleFeed live (d + liveFeed) (d + liveFeedOwner) (d + liveFeedId)
        (boundState.readU8 (d + feedKind)) ((boundState.readU8 (d + flags) &&& FLAG_PIN_LIVE_FID) != 0)
        true (boundState.readU64 (d + maxFeedAge)) now ts boundState = .ok (rawP, rawC) boundState ∧
      (if rawP > 0 then do
        let maxC ← mulDiv64 rawP (boundState.readU64 (d + maxConfBps)) BPS_DEN
        return decide (rawC ≤ maxC) else pure false : SolanaM Bool) boundState = .ok confOk ready ∧
      crankCandidate d m mark last move now maxStep rawP empty confOk ready = .ok next beforeCpi ∧
      (STACK_MEM_HI.toNat ≤ d.toNat → d.toNat + 376 ≤ 2 ^ 64 →
      (∀ x : UInt64, inSpan d 376 x → afterCpi.mem x = beforeCpi.mem x) →
      t.readU64 (d + ewmaPrice) = next ∧ t.readU64 (d + lastCrankSlot) = now ∧
      t.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) ∧
      t.readU64 (d + lastLivePrice) =
        if rawP > 0 && confOk then (if rawP < BPS_DEN then BPS_DEN else rawP)
        else s.readU64 (d + lastLivePrice)) := by
  obtain ⟨n, cfg, ix, progId, mkt, live, pda, prog, now, ts, clockState, boundState, maxStep, next,
    hparse, hc0, hc1, hc2, hc3, hc, hb, hArm⟩ := ewmaOracle_crank_binds_horizon_and_cpi_price h
  obtain ⟨hspC, hhiC, hmC⟩ := getClock_above (by omega) hHi hc
  obtain ⟨hspB, hhiB, hmB⟩ := mulDiv64_above (by omega) hhiC hb
  have hmBound : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → boundState.mem x = s.mem x :=
    fun x hx => (hmB x hx).trans (hmC x hx)
  have hRead : ∀ {bc ac : SvmState} {la : Option UInt64},
      cpiUpdateOracle cfg mkt pda prog next (boundState.readU8 (cfg.dataPtr + pdaBump)) bc = .ok () ac →
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → bc.mem x = s.mem x) →
      CrankReturn cfg mkt pda prog next now (boundState.readU8 (cfg.dataPtr + pdaBump)) la bc t →
      STACK_MEM_HI.toNat ≤ cfg.dataPtr.toNat → cfg.dataPtr.toNat + 376 ≤ 2 ^ 64 →
      (∀ x : UInt64, inSpan cfg.dataPtr 376 x → ac.mem x = bc.mem x) →
      t.readU64 (cfg.dataPtr + ewmaPrice) = next ∧ t.readU64 (cfg.dataPtr + lastCrankSlot) = now ∧
      t.readU16 (cfg.dataPtr + ahBandBps) = s.readU16 (cfg.dataPtr + ahBandBps) ∧
      t.readU64 (cfg.dataPtr + lastLivePrice) =
        match la with | some p => p | none => s.readU64 (cfg.dataPtr + lastLivePrice) := by
    intro bc ac la hCpi hbm hRet hlo hd hcpi
    obtain ⟨ac', hCpi', hEwma, hSlot, hBand, hLive⟩ := ewmaOracle_crank_readback hd hRet
    cases hCpi.symm.trans hCpi'
    have hbc : memEqRange bc.mem s.mem cfg.dataPtr 376 := fun x hx =>
      hbm x (by simp only [inSpan] at hx
                omega)
    have hac : memEqRange ac.mem bc.mem cfg.dataPtr 376 := hcpi
    simp only [ahBandBps, lastLivePrice] at hBand hLive ⊢
    refine ⟨hEwma, hSlot, hBand.trans (by svm_raw_read), ?_⟩
    cases la with
    | some p => exact hLive
    | none =>
      dsimp only at hLive ⊢
      have h3 : (cfg.dataPtr + 368).toNat = cfg.dataPtr.toNat + 368 :=
        u64_add_toNat_noWrap (by simp only [UInt64.reduceToNat]
                                 omega)
      have sub : ∀ x, inSpan (cfg.dataPtr + 368) 8 x → inSpan cfg.dataPtr 376 x := fun x hx => by
        simp only [inSpan, UInt64.reduceToNat] at hx ⊢
        omega
      exact hLive.trans ((readU64_eq_of_memEqRange (by omega) fun x hx => hac x (sub x hx)).trans
        (readU64_eq_of_memEqRange (by omega) fun x hx => hbc x (sub x hx)))
  by_cases hs : (s.readU8 (cfg.dataPtr + state) == STATE_SETTLING) = true
  · rw [ite_eq_left hs] at hArm
    obtain ⟨hRet, hNext⟩ := hArm
    have ⟨afterCpi, _, _, hCpi, _, _, _⟩ := hRet
    refine ⟨n, cfg, ix, progId, mkt, live, pda, prog, now, ts, clockState, boundState,
      boundState, afterCpi, maxStep, next, hparse, hc0, hc1, hc2, hc3, hc, hb, hCpi, hmBound, ?_⟩
    rw [ite_eq_left hs]
    exact ⟨rfl, hNext, fun hlo hd hcpi => hRead hCpi hmBound hRet hlo hd hcpi⟩
  · rw [ite_eq_right hs] at hArm
    obtain ⟨rawP, rawC, feedState, ready, after, confOk, hFeed, _, hConf, _, hCand, hRet, _⟩ := hArm
    have hFeedEq : feedState = boundState := TypedReduceOnlyAdmission.parse_pure hFeed
    rw [hFeedEq] at hFeed hConf
    have hReady : boundState.stackSp.toNat - 8 ≤ ready.stackSp.toNat ∧ ready.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
        ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → ready.mem x = boundState.mem x := by
      by_cases hp : rawP > 0
      · simp only [hp, ↓reduceIte] at hConf
        obtain ⟨_, _, hMul, hPure⟩ := step_bind hConf
        cases hPure
        exact mulDiv64_above (by omega) hhiB hMul
      · simp only [hp, ↓reduceIte] at hConf
        cases hConf
        exact ⟨by omega, hhiB, fun _ _ => rfl⟩
    obtain ⟨hspR, hhiR, hmR⟩ := hReady
    have hmAfter : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → after.mem x = s.mem x :=
      fun x hx => (crankCand_above (by omega) hhiR hCand x hx).trans ((hmR x hx).trans (hmBound x hx))
    have ⟨afterCpi, _, _, hCpi, _, _, _⟩ := hRet
    refine ⟨n, cfg, ix, progId, mkt, live, pda, prog, now, ts, clockState, boundState,
      after, afterCpi, maxStep, next, hparse, hc0, hc1, hc2, hc3, hc, hb, hCpi, hmAfter, ?_⟩
    rw [ite_eq_right hs]
    refine ⟨rawP, rawC, ready, confOk, hFeed, hConf, hCand, fun hlo hd hcpi => ?_⟩
    by_cases hLiveB : (decide (rawP > 0) && confOk) = true
    · simp only [hLiveB, ↓reduceIte] at hRet ⊢
      exact hRead hCpi hmAfter hRet hlo hd hcpi
    · simp only [hLiveB, Bool.false_eq_true, ↓reduceIte] at hRet ⊢
      exact hRead hCpi hmAfter hRet hlo hd hcpi
def copyKeys (d : Ptr) : List (UInt64 × Ptr) → SolanaM Unit
  | [] => pure ()
  | (off, src) :: rest => pubkeyCopy (d + off) src >>= fun _ => copyKeys d rest
def keySources (perc mkt live settle : AccountView) : List (UInt64 × Ptr) :=
  [(percProg, perc.keyPtr), (market, mkt.keyPtr), (liveFeed, live.keyPtr),
    (liveFeedOwner, live.ownerPtr), (settleFeed, settle.keyPtr), (settleFeedOwner, settle.ownerPtr)]
def SafeKeys (d : Ptr) (keys : List (UInt64 × Ptr)) : Prop := ∀ off src, (off, src) ∈ keys → src.toNat + 32 ≤ 2 ^ 64 ∧
    (src.toNat + 32 ≤ d.toNat ∨ d.toNat + 376 ≤ src.toNat)
def initWords (d age conf horizon expiry lo hi settleAge settleConf mark now decay : UInt64) : SolanaM Unit :=
  storeU64 d maxFeedAge age >>= fun _ => storeU64 d maxConfBps conf >>= fun _ =>
    storeU64 d markHorizonSlots horizon >>= fun _ => storeU64 d expirySlot expiry >>= fun _ =>
      storeU64 d minSettlePrice lo >>= fun _ => storeU64 d maxSettlePrice hi >>= fun _ =>
        storeU64 d settleMaxAge settleAge >>= fun _ => storeU64 d settleMaxConfBps settleConf >>= fun _ =>
          storeU64 d ewmaPrice mark >>= fun _ => storeU64 d settledPrice 0 >>= fun _ =>
            storeU64 d lastCrankSlot now >>= fun _ => storeU64 d decaySlots decay >>= fun _ =>
              storeU64 d lastLivePrice mark
private def writeBandAndKeys (d : Ptr) (band : UInt16) (ks : List (UInt64 × Ptr)) : SolanaM Unit := do
  storeU16 d ahBandBps band
  copyKeys d ks
private theorem copyInitWords_eq (d : Ptr) (band : UInt16) (perc mkt live settle : AccountView) (words : SolanaM Unit) :
    (writeBandAndKeys d band (keySources perc mkt live settle) >>= fun _ => words) =
      storeU16 d ahBandBps band >>= fun _ => pubkeyCopy (d + percProg) perc.keyPtr >>= fun _ =>
      pubkeyCopy (d + market) mkt.keyPtr >>= fun _ => pubkeyCopy (d + liveFeed) live.keyPtr >>= fun _ =>
      pubkeyCopy (d + liveFeedOwner) live.ownerPtr >>= fun _ => pubkeyCopy (d + settleFeed) settle.keyPtr >>= fun _ =>
      pubkeyCopy (d + settleFeedOwner) settle.ownerPtr >>= fun _ => words := by
  simp only [writeBandAndKeys, keySources, copyKeys, bind_assoc, pure_bind]
private theorem initWordsOut {d age conf horizon expiry lo hi sa sc mark now decay : UInt64} {s t : SvmState}
    (hd : d.toNat + 376 ≤ 2 ^ 64) (h : initWords d age conf horizon expiry lo hi sa sc mark now decay s = .ok () t) :
    t.readU64 (d + markHorizonSlots) = horizon ∧ t.readU64 (d + expirySlot) = expiry ∧
    t.readU64 (d + decaySlots) = decay ∧ t.readU64 (d + lastLivePrice) = mark ∧
    t.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) ∧
    ∀ off : UInt64, off.toNat + 32 ≤ 272 → readPubkey t (d + off) = readPubkey s (d + off) := by
  unfold initWords at h
  svm_symexec h
  exact ⟨by svm_frame_close, by svm_frame_close, by svm_frame_close, by svm_frame_close,
    by svm_frame_close, fun off ho => by svm_frame_close⟩
private theorem copiedKeys {d : Ptr} {perc mkt live settle : AccountView} {s u : SvmState}
    (copies : copyKeys d (keySources perc mkt live settle) s = .ok () u)
    (hd : d.toNat + 376 ≤ 2 ^ 64) (safe : SafeKeys d (keySources perc mkt live settle))
    {k : UInt64 × Ptr} (hk : k ∈ keySources perc mkt live settle) :
    k.1.toNat + 32 ≤ 272 ∧ readPubkey u (d + k.1) = readPubkey s k.2 := by
  simp only [keySources, copyKeys] at copies
  svm_symexec copies
  have := safe _ _ hk
  simp only [keySources, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals exact ⟨by decide, Eq.trans (by svm_frame_close) (by svm_frame_close)⟩
private theorem copyKeys_pres_band {d : Ptr} {ks : List (UInt64 × Ptr)} {s u : SvmState}
    (hd : d.toNat + 376 ≤ 2 ^ 64) (hks : ∀ k ∈ ks, 12 ≤ k.1.toNat ∧ k.1.toNat + 32 ≤ 272)
    (h : copyKeys d ks s = .ok () u) : u.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) := by
  induction ks generalizing s with
  | nil => cases h
           rfl
  | cons k rest ih =>
    obtain ⟨_, s1, h1, hr⟩ := step_bind h
    have hk := hks k List.mem_cons_self
    have hp : s1.readU16 (d + ahBandBps) = s.readU16 (d + ahBandBps) := by
      svm_symexec h1
      svm_frame_close
    exact (ih (fun x hx => hks x (List.mem_cons_of_mem _ hx)) hr).trans hp
private theorem writeBandAndKeys_out {d : Ptr} {band : UInt16} {perc mkt live settle : AccountView} {s u : SvmState}
    (h : writeBandAndKeys d band (keySources perc mkt live settle) s = .ok () u) :
    ∃ keyState, copyKeys d (keySources perc mkt live settle) keyState = .ok () u ∧
      (d.toNat + 376 ≤ 2 ^ 64 → u.readU16 (d + ahBandBps) = band) := by
  unfold writeBandAndKeys at h
  obtain ⟨_, keyState, hw, copies⟩ := step_bind h
  refine ⟨keyState, copies, fun hd => (copyKeys_pres_band hd ?_ copies).trans (by svm_raw_read)⟩
  intro k hk
  simp only [keySources, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only
  all_goals decide

/-- Initialization checks the exact EV budget, caches funding decay, and writes horizon, expiry, and band. -/
theorem ewmaOracle_init_binds_evBudget_and_state
    {input : Ptr} {s t : SvmState} (h : handleInitEwmaOracle input s = .ok () t) :
    ∃ (n : UInt64) (cfg : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (pda perc mkt live settle : AccountView) (marketState : SvmState),
    parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok pda s ∧ nextCursor pda s = .ok perc s ∧
    nextCursor perc s = .ok mkt s ∧ nextCursor mkt s = .ok live s ∧
    verifyEwoPda cfg pda (s.readU8 (ix.ptr + 1)) progId s = .ok () marketState ∧
    (if n ≥ 6 then nextCursor live marketState = .ok settle marketState else settle = live) ∧ let d := cfg.dataPtr
    let m := mkt.dataPtr
    let cfgFunding := marketState.readU64 (m + fundingCfg)
    let decay := (cfgFunding >>> 48) &&& 0xFFFF
    let move := marketState.readU64 (m + maxMoveBps)
    let horizon := s.readU64 (ix.ptr + 24)
    let expiry := s.readU64 (ix.ptr + 32)
    (s.readU16 (ix.ptr + 5)).toUInt64 ≤ BPS_DEN ∧
    evBudgetOkU64 move ((cfgFunding >>> 32) &&& 0xFFFF) decay (marketState.readU64 (m + tradeFeeBps)) horizon = true ∧
    readPubkey marketState (m + oracleAuth) = readPubkey marketState pda.keyPtr ∧ ∃ keyState wordState now,
    copyKeys d (keySources perc mkt live settle) keyState = .ok () wordState ∧
    initWords d (s.readU64 (ix.ptr + 8)) (s.readU64 (ix.ptr + 16)) horizon expiry (s.readU64 (ix.ptr + 40))
      (s.readU64 (ix.ptr + 48)) (s.readU64 (ix.ptr + 56)) (s.readU64 (ix.ptr + 64))
      (marketState.readU64 (m + markPrice)) now decay wordState = .ok () t ∧
    (d.toNat + 376 ≤ 2 ^ 64 → t.readU64 (d + markHorizonSlots) = horizon ∧ t.readU64 (d + expirySlot) = expiry ∧
    t.readU64 (d + decaySlots) = decay ∧ t.readU64 (d + lastLivePrice) = marketState.readU64 (m + markPrice) ∧
    t.readU16 (d + ahBandBps) = s.readU16 (ix.ptr + 5) ∧ (SafeKeys d (keySources perc mkt live settle) →
    ∀ k ∈ keySources perc mkt live settle, readPubkey t (d + k.1) = readPubkey keyState k.2)) := by
  unfold handleInitEwmaOracle at h
  simp (config := { zeta := false }) only [← initWords.eq_1, ← copyInitWords_eq] at h
  obtain ⟨⟨n, cfg, ix, progId⟩, hp, h⟩ := step_parseIxOnly h
  svm_symexec h
  obtain ⟨_, marketState, hVerified, h⟩ := step_bind h
  svm_symexec h
  replace h := (do_ite_ok_iff ..).mp h |>.elim (fun arm => (step_require (step_require arm.2).2).2) And.right
  svm_symexec +split h
  all_goals
    obtain ⟨⟨now, _⟩, _, -, h⟩ := step_bind h
    svm_symexec +split h
  all_goals
    obtain ⟨_, wordState, bk, words⟩ := step_bind h
    obtain ⟨keyState, keys, bandK⟩ := writeBandAndKeys_out bk
    refine ⟨n, cfg, ix, progId, ewoPda, percProg, mkt, liveFeed, _, marketState, hp, hcursor, hcursor_1,
      hcursor_2, hcursor_3, hVerified, ?_, hreq_12, hreq_23, hreq_17, keyState, wordState, now, keys, words,
      fun hd => ?_⟩
    · split
      all_goals first | exact hcursor_4 | exact absurd ‹n ≥ 6› ‹¬n ≥ 6› | rfl
    obtain ⟨hor, exp, decay, lastLive, bandW, keep⟩ := initWordsOut hd words
    refine ⟨hor, exp, decay, lastLive, bandW.trans (bandK hd), fun safe k hk => ?_⟩
    obtain ⟨bound, key⟩ := copiedKeys keys hd safe hk
    exact (keep _ bound).trans key
end Percolator.Verify.AbstractCompanionEwmaState
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompanionEwmaState."
