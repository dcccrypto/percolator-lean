import Percolator.Oracles.Proofs.OraclesPyth

/-!
# Percolator.Oracles.Proofs.OracleAdapterCrank

Kernel-pure proofs of `AdapterCrankGuardAndClamp` and `AdapterCrankRejectsStaleOrBadFeed`
directly over REAL compiled `Percolator.OracleAdapter.dispatch` under `AgaveTxBounds`.
-/
namespace Percolator.Oracles.Proofs

open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.SymExec LeanSVM.Math LeanSVM.AccountView
open Percolator Percolator.OracleAdapter Percolator.Oracles.Audit

private theorem withCpi_readU8 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    ({ s with cpiHandler := h }).readU8 p = s.readU8 p := rfl

private theorem withCpi_readU32 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    ({ s with cpiHandler := h }).readU32 p = s.readU32 p := rfl

private theorem withCpi_readU64 (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    ({ s with cpiHandler := h }).readU64 p = s.readU64 p := rfl

private theorem withCpi_readPubkey (s : SvmState) (h : VerifyCpiHandler) (p : Ptr) :
    readPubkey { s with cpiHandler := h } p = readPubkey s p := rfl

theorem ewmaBlendU64_bounds (prev spot alphaBps : UInt64)
    (hPrevMax : prev ≤ MAX_PRICE) (hSpotMax : spot ≤ MAX_PRICE) (hPrevPos : 0 < prev) :
    let res := ewmaBlendU64 prev spot alphaBps
    min prev.toNat spot.toNat ≤ res.toNat ∧ res.toNat ≤ max prev.toNat spot.toNat := by
  have hPMax : prev.toNat ≤ 1_000_000_000_000 := UInt64.le_iff_toNat_le.mp hPrevMax
  have hSMax : spot.toNat ≤ 1_000_000_000_000 := UInt64.le_iff_toNat_le.mp hSpotMax
  have hPPos : 0 < prev.toNat := UInt64.lt_iff_toNat_lt.mp hPrevPos
  have hBps : BPS_DEN.toNat = 10_000 := rfl
  unfold ewmaBlendU64
  by_cases hTriv : (prev == 0 || alphaBps == 0 || alphaBps >= BPS_DEN) = true
  · simp only [hTriv, ↓reduceIte]
    omega
  · simp only [hTriv, Bool.false_eq_true, ↓reduceIte]
    by_cases hGt : spot > prev
    · simp only [hGt, ↓reduceIte]
      have hSLt : prev.toNat < spot.toNat := UInt64.lt_iff_toNat_lt.mp hGt
      have hdNat : (spot - prev).toNat = spot.toNat - prev.toNat :=
        UInt64.toNat_sub_of_le spot prev (UInt64.le_of_lt hGt)
      have hStepLe : (if ((spot - prev) * alphaBps + (BPS_DEN - 1)) / BPS_DEN < spot - prev
          then ((spot - prev) * alphaBps + (BPS_DEN - 1)) / BPS_DEN else spot - prev).toNat ≤
          (spot - prev).toNat := by
        split
        · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
        · exact Nat.le_refl _
      have hAdd : (prev + if ((spot - prev) * alphaBps + (BPS_DEN - 1)) / BPS_DEN < spot - prev
          then ((spot - prev) * alphaBps + (BPS_DEN - 1)) / BPS_DEN else spot - prev).toNat =
          prev.toNat + (if ((spot - prev) * alphaBps + (BPS_DEN - 1)) / BPS_DEN < spot - prev
          then ((spot - prev) * alphaBps + (BPS_DEN - 1)) / BPS_DEN else spot - prev).toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
      rw [hAdd]
      omega
    · simp only [hGt, ↓reduceIte]
      have hSLe : spot.toNat ≤ prev.toNat := by
        have hNotGt : ¬ (prev < spot) := hGt
        rw [UInt64.lt_iff_toNat_lt] at hNotGt
        omega
      have hdNat : (prev - spot).toNat = prev.toNat - spot.toNat :=
        UInt64.toNat_sub_of_le prev spot (UInt64.le_iff_toNat_le.mpr hSLe)
      have hStepLe : (if ((prev - spot) * alphaBps + (BPS_DEN - 1)) / BPS_DEN < prev - spot
          then ((prev - spot) * alphaBps + (BPS_DEN - 1)) / BPS_DEN else prev - spot).toNat ≤
          (prev - spot).toNat := by
        split
        · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
        · exact Nat.le_refl _
      have hSub : (prev - if ((prev - spot) * alphaBps + (BPS_DEN - 1)) / BPS_DEN < prev - spot
          then ((prev - spot) * alphaBps + (BPS_DEN - 1)) / BPS_DEN else prev - spot).toNat =
          prev.toNat - (if ((prev - spot) * alphaBps + (BPS_DEN - 1)) / BPS_DEN < prev - spot
          then ((prev - spot) * alphaBps + (BPS_DEN - 1)) / BPS_DEN else prev - spot).toNat :=
        UInt64.toNat_sub_of_le prev _ (UInt64.le_iff_toNat_le.mpr (by omega))
      rw [hSub]
      omega

private theorem cpiFree_nextCursor (v : AccountView) : CpiFree (AccountView.nextCursor v) := by
  intro s
  unfold AccountView.nextCursor
  simp only [Bind.bind, SolanaM.bind, rawLoadU8]
  split
  · constructor
    · intro _ _ h
      cases h
      rfl
    · intro _ _ h
      cases h
  · constructor
    · intro _ _ h
      cases h
      rfl
    · intro _ _ h
      cases h

private theorem cpiFree_skipAccounts (p : Ptr) (k : UInt64) :
    CpiFree (Input.skipAccounts p k) := by
  induction kNat : k.toNat generalizing p k with
  | zero =>
    have hk0 : k = 0 := UInt64.toNat_inj.mp (by
        rw [kNat]
        rfl)
    subst hk0
    intro s
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    constructor
    · intro _ _ h
      cases h
      rfl
    · intro _ _ h
      cases h
  | succ m ih =>
    have hkNe : k ≠ 0 := fun h => by
      subst h
      simp at kNat
    unfold Input.skipAccounts
    simp only [hkNe, ↓reduceDIte]
    have hNext : (k - 1).toNat = m := by
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub_of_le k 1 (UInt64.le_iff_toNat_le.mpr (by omega)), h1, kNat]
      omega
    exact CpiFree.bind (cpiFree_nextCursor p) (fun next => ih next (k - 1) hNext)

private theorem cpiFree_parseIxOnly (input : Ptr) : CpiFree (Input.parseIxOnly input) := by
  unfold Input.parseIxOnly
  refine CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ =>
    CpiFree.bind (cpiFree_skipAccounts _ _) fun _ =>
    CpiFree.bind (CpiFree.of_pure fun _ => ⟨_, rfl⟩) fun _ => CpiFree.pure _

private theorem cpiFree_rawLoadU8 (p : Ptr) : CpiFree (rawLoadU8 p) :=
  CpiFree.of_pure fun _ => ⟨_, rfl⟩

/-- Exact pre-CPI validation prefix of `handleCrank` (up to `baseConfOk` & non-hybrid check). -/
def crankCorePre (input : Ptr) :
    SolanaM (UInt64 × AccountView × AccountView × AccountView × AccountView × AccountView ×
      UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt8 × UInt8 × UInt64 × UInt64 ×
      UInt64 × UInt64 × Bool) := do
  let (n, adp, _, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 5) Err.notEnoughAccountKeys
  let mkt         ← AccountView.nextCursor adp
  let feed        ← AccountView.nextCursor mkt
  let oracAuthPda ← AccountView.nextCursor feed
  let percProg    ← AccountView.nextCursor oracAuthPda
  SolanaM.require ((← rawLoadU8 adp) == ABI.nonDupMarker &&
                   (← rawLoadU8 mkt) == ABI.nonDupMarker &&
                   (← rawLoadU8 feed) == ABI.nonDupMarker &&
                   (← rawLoadU8 oracAuthPda) == ABI.nonDupMarker &&
                   (← rawLoadU8 percProg) == ABI.nonDupMarker) PErr.aliasedAccounts
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr adp) progId) Err.illegalOwner
  let adpLen ← AccountView.dataLen adp
  SolanaM.require (validAdapterSize adpLen) Err.invalidAccountData
  let aData := AccountView.dataPtr adp
  SolanaM.require ((← loadU32 aData AdpOff.magic) == MAGIC_ADAPTER) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (aData + AdpOff.percProg)) OErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (aData + AdpOff.market))   PErr.marketMismatch
  let (curSlot, curTs) ← getClockSlotAndTs
  let maxAge     ← loadU64 aData AdpOff.maxFeedAge
  let maxConfBps ← loadU64 aData AdpOff.maxConfBps
  let feedType   ← loadU8  aData AdpOff.feedType
  let flags      ← loadU8  aData AdpOff.flags
  let alphaBps   ← loadU64 aData AdpOff.ewmaAlphaBps
  let prevEwma   ← loadU64 aData AdpOff.ewmaPrice
  let isHybrid   := (flags &&& FLAG_HYBRID_AH) != 0
  let (rawBaseP, baseC) ← parseOracleFeed feed
    (aData + AdpOff.feedAccount) (aData + AdpOff.feedOwner) (aData + AdpOff.feedId)
    feedType ((flags &&& FLAG_PIN_FID) != 0) isHybrid maxAge curSlot curTs
  let baseConfOk : Bool ← if rawBaseP > 0 then do
      let maxBaseC ← mulDiv64 rawBaseP maxConfBps BPS_DEN
      if baseC <= maxBaseC then pure true else pure false
    else pure false
  return (n, adp, mkt, feed, oracAuthPda, percProg, adpLen, curSlot, curTs, maxAge, maxConfBps,
    feedType, flags, alphaBps, prevEwma, rawBaseP, baseC, baseConfOk)

def crankCorePost
    (r : UInt64 × AccountView × AccountView × AccountView × AccountView × AccountView ×
      UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt8 × UInt8 × UInt64 × UInt64 ×
      UInt64 × UInt64 × Bool) : SolanaM Unit := do
  let (n, adp, mkt, feed, oracAuthPda, percProg, adpLen, curSlot, curTs, maxAge, maxConfBps,
    feedType, flags, alphaBps, prevEwma, rawBaseP, _, baseConfOk) := r
  let aData := AccountView.dataPtr adp
  let isHybrid := (flags &&& FLAG_HYBRID_AH) != 0
  let useEwma  := alphaBps > 0 || isHybrid
  let newBaseId ← (if isHybrid then
      prepareHybridBase adp mkt feed percProg adpLen curSlot feedType (rawBaseP > 0 && baseConfOk)
    else pure 0)
  let baseP ← if rawBaseP > 0 && baseConfOk && (!isHybrid || newBaseId != 0) then do
      if useEwma then
        SolanaM.require (← AccountView.isWritable adp) Err.invalidAccountData
        let maxDevBps ← loadU64 aData AdpOff.ewmaMaxDevBps
        let clampedBase ← if maxDevBps > 0 && prevEwma > 0 then do
            let maxDev ← mulDiv64Ceil prevEwma maxDevBps BPS_DEN
            if rawBaseP > prevEwma then
              let d := rawBaseP - prevEwma
              pure (if d > maxDev then prevEwma + maxDev else rawBaseP)
            else
              let d := prevEwma - rawBaseP
              pure (if d > maxDev then (if prevEwma > maxDev then prevEwma - maxDev else 1) else rawBaseP)
          else pure rawBaseP
        let nextEwma := ewmaBlendU64 prevEwma clampedBase alphaBps
        storeU64 aData AdpOff.ewmaPrice nextEwma
        pure nextEwma
      else pure rawBaseP
    else if isHybrid then do
      if rawBaseP == 0 then
        SolanaM.require (prevEwma > 0) OErr.feedStale
      else
        SolanaM.require (prevEwma > 0) OErr.feedWideConf
      pure prevEwma
    else SolanaM.fail OErr.feedWideConf
  let feedPrice ← if (flags &&& FLAG_HAS_QUOTE) != 0 then do
      SolanaM.require (n >= 6) Err.notEnoughAccountKeys
      let qFeed ← AccountView.nextCursor percProg
      SolanaM.require ((← rawLoadU8 qFeed) == ABI.nonDupMarker) PErr.aliasedAccounts
      let qType ← loadU8 aData AdpOff.quoteFeedType
      let (qP, qC) ← parseOracleFeed qFeed
        (aData + AdpOff.quoteFeed) (aData + AdpOff.quoteFeedOwner) (aData + AdpOff.quoteFeedId)
        qType ((flags &&& FLAG_PIN_QFID) != 0) false maxAge curSlot curTs
      let maxQC ← mulDiv64 qP maxConfBps BPS_DEN
      SolanaM.require (qC <= maxQC) OErr.feedWideConf
      let ratioP ← mulDiv64 baseP POS_SCALE qP
      SolanaM.require (ratioP > 0 && ratioP <= MAX_PRICE) PErr.invalidParams
      pure ratioP
    else pure baseP
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  let oldP ← loadU64 mData MktOff.markPrice
  let lastSlot ← loadU64 mData MktOff.lastOracleSlot
  let oiL ← loadU64 mData MktOff.oiLong
  let oiS ← loadU64 mData MktOff.oiShort
  let rL  ← loadU64 mData MktOff.rawBasisLong
  let rS  ← loadU64 mData MktOff.rawBasisShort
  let isEmpty := oiL == 0 && oiS == 0 && rL == 0 && rS == 0
  let rawMaxMove ← loadU64 mData MktOff.maxMoveBps
  let mktFundCfg ← loadU64 mData MktOff.fundingCfg
  let rawFundBps ← loadU64 aData AdpOff.fundingBpsPerStep
  let prem ← loadU64 mData MktOff.premiumEwma
  let maxStale ← loadU64 mData MktOff.maxStaleness
  let (newP, fundSign,
      fundDue) ← crankStepAndFunding oldP feedPrice rawMaxMove rawFundBps mktFundCfg prem curSlot lastSlot maxStale isEmpty
  let fundK ← wholeFunding fundSign fundDue oiL oiS rL rS
  invokeOracleUpdate adp mkt oracAuthPda percProg newP fundSign fundK
  commitBasePublication aData newBaseId curSlot

private theorem solanaM_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β)
    (g : β → SolanaM γ) : ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  cases h : m s with
  | ok a s1 => simp [Bind.bind, SolanaM.bind, h]
  | err e s1 => simp [Bind.bind, SolanaM.bind, h]

private theorem solanaM_pure_bind {α β : Type} (a : α) (f : α → SolanaM β) :
    (Pure.pure a >>= f) = f a := rfl

private theorem solanaM_ite_bind {α β : Type} (p : Prop) [Decidable p]
    (t f : SolanaM α) (g : α → SolanaM β) :
    ((if p then t else f) >>= g) = (if p then t >>= g else f >>= g) := by
  split
  · rfl
  · rfl

theorem handleCrank_eq_pre_bind_post (input : Ptr) (s : SvmState) :
    handleCrank input s = (crankCorePre input >>= crankCorePost) s := by
  have hFn : handleCrank input = (crankCorePre input >>= crankCorePost) := by
    rw [funext handleCrank_eq_stages]
    unfold crankBody crankCorePre crankCorePost
    dsimp only
    simp only [Percolator.Oracle.Impl.crankGuards, Percolator.Oracle.Impl.run_bind, Percolator.Oracle.Impl.run_pure,
      Percolator.Oracle.Impl.run_check, Percolator.Oracle.Impl.run_same, Percolator.Oracle.Impl.run_size,
      Percolator.Oracle.Impl.run_tag, LeanSVM.Verify.Query.Key.ptr, (Percolator.Oracle.Impl.adapterSlots_eval _ _ _ _ _).1,
      (Percolator.Oracle.Impl.adapterSlots_eval _ _ _ _ _).2.1,
      (Percolator.Oracle.Impl.adapterSlots_eval _ _ _ _ _).2.2.2.2]
    simp (maxSteps := 1000000) only [solanaM_bind_assoc, solanaM_pure_bind, solanaM_ite_bind]
  exact congrFun hFn s

private theorem cpiFree_crankCorePre (input : Ptr) : CpiFree (crankCorePre input) := by
  unfold crankCorePre
  dsimp only
  repeat (first
    | intro _
    | apply cpiFree_parseIxOnly
    | apply cpiFree_nextCursor
    | apply cpiFree_rawLoadU8
    | apply cpiFree_getClockSlotAndTs
    | apply cpiFree_parseOracleFeed
    | apply CpiFree.pure
    | apply CpiFree.fail
    | apply CpiFree.require
    | apply CpiFree.pubkeyEq
    | apply CpiFree.loadU8
    | apply CpiFree.loadU32
    | apply CpiFree.loadU64
    | apply CpiFree.dataLen
    | apply CpiFree.mulDiv64
    | apply CpiFree.ite
    | apply CpiFree.bind)

theorem crankCorePre_ok_facts
    {c : Chain} {pid : Pubkey} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {cpiH : VerifyCpiHandler}
    {r : UInt64 × AccountView × AccountView × AccountView × AccountView × AccountView ×
      UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt8 × UInt8 × UInt64 × UInt64 ×
      UInt64 × UInt64 × Bool} {u : SvmState}
    (hB : AgaveTxBounds c ms sg ix)
    (hOk : crankCorePre ACC_MEM_LO { serializeTx c ms sg ix pid with cpiHandler := cpiH } = .ok r u) :
    ∃ adp mkt feed oracPda percProg rest curTs rawBaseP baseC baseConfOk,
      ms = adp :: mkt :: feed :: oracPda :: percProg :: rest ∧
      let specs := txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg
      let a0 := readAdapter (c.acctOrEmpty adp.key).data
      ((specs[0]'(by
          rw [txAccSpecs_length]
          simp)).isDup = false ∧
       (specs[1]'(by
          rw [txAccSpecs_length]
          simp)).isDup = false ∧
       (specs[2]'(by
          rw [txAccSpecs_length]
          simp)).isDup = false ∧
       (specs[3]'(by
          rw [txAccSpecs_length]
          simp)).isDup = false ∧
       (specs[4]'(by
          rw [txAccSpecs_length]
          simp)).isDup = false) ∧
      u.stackSp = STACK_MEM_HI - 40 ∧
      u.cpiTrace = [] ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → u.mem x = (serializeTx c ms sg ix pid).mem x) ∧
      r = (UInt64.ofNat specs.length,
        accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1,
        accPtr ACC_MEM_LO specs 2, accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4,
        UInt64.ofNat (c.acctOrEmpty adp.key).data.size, c.slot, curTs,
        a0.maxFeedAge, a0.maxConfBps, a0.feedType, a0.flags,
        a0.ewmaAlphaBps, a0.ewmaPrice, rawBaseP, baseC, baseConfOk) ∧
      (c.acctOrEmpty adp.key).owner = pid ∧
      validAdapterSize (c.acctOrEmpty adp.key).data.size.toUInt64 = true ∧
      a0.magic = MAGIC_ADAPTER ∧
      percProg.key = a0.percProg ∧
      mkt.key = a0.market ∧
      feed.key = a0.feedAccount ∧
      (c.acctOrEmpty feed.key).owner = a0.feedOwner ∧
      (a0.feedType ≤ FEED_SWITCHBOARD ∧
       (a0.feedType = FEED_CHAINLINK → 248 ≤ (c.acctOrEmpty feed.key).data.size) ∧
       (a0.feedType = FEED_SWITCHBOARD →
         SwitchboardOff.minSize.toNat ≤ (c.acctOrEmpty feed.key).data.size)) ∧
      (a0.feedType = FEED_PYTH_V2 → (a0.flags &&& FLAG_PIN_FID) ≠ 0 →
        byteArrayReadPubkey (c.acctOrEmpty feed.key).data PythOff.feedId.toNat = a0.feedId) ∧
      (a0.feedType = FEED_PYTH_V2 → ((a0.flags &&& FLAG_HYBRID_AH) = 0 ∨ 0 < rawBaseP) →
        let fd := (c.acctOrEmpty feed.key).data
        let pv := readPythV2 fd
        PythOff.minSize.toNat ≤ fd.size ∧ pv.disc = DISC_PYTH_V2 ∧ pv.verLevel = 1 ∧
        0 < pv.rawPrice ∧ (pv.rawPrice >>> 63) = 0 ∧
        pythFreshOk pv c.slot c.unixTimestamp a0.maxFeedAge ∧
        pythScaleOk pv.rawPrice pv.rawConf pv.rawExpo rawBaseP baseC ∧
        (baseConfOk = true ↔
          baseC.toNat ≤ rawBaseP.toNat * a0.maxConfBps.toNat / BPS_DEN.toNat)) ∧
      (a0.feedType = FEED_CUSTOM → ((a0.flags &&& FLAG_HYBRID_AH) = 0 ∨ 0 < rawBaseP) →
        let f0 := readCustomFeed (c.acctOrEmpty feed.key).data
        FeedOff.size.toNat ≤ (c.acctOrEmpty feed.key).data.size ∧
        f0.magic = MAGIC_FEED ∧
        f0.publishSlot ≤ c.slot ∧
        (c.slot - f0.publishSlot) ≤ a0.maxFeedAge ∧
        0 < f0.price ∧ f0.price ≤ MAX_PRICE ∧
        rawBaseP = f0.price ∧
        (baseConfOk = true ↔
          f0.conf.toNat ≤ f0.price.toNat * a0.maxConfBps.toNat / BPS_DEN.toNat)) := by
  have hv := hB.valid_input_withCpi pid cpiH
  have hSpLen : (txAccSpecs c ms sg).length = ms.length := txAccSpecs_length c ms sg
  unfold crankCorePre at hOk
  obtain ⟨⟨n, adpP, ixS, progIdP⟩, hParse, hOk⟩ := step_parseIxOnly hOk
  rw [parseIxOnly_withCpi (pid := pid) (cpiH := cpiH) hB] at hParse
  cases hParse
  svm_symexec hOk
  have hNGe5 : 5 ≤ ms.length := length_ge_of_u64 hB (by decide) hreq
  rcases ms with _ | ⟨adp, _ | ⟨mkt, _ | ⟨feed, _ | ⟨oracPda, _ | ⟨percProg, rest⟩⟩⟩⟩⟩
  · simp at hNGe5
  · simp at hNGe5
  · simp at hNGe5
  · simp at hNGe5
  · simp at hNGe5
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 0) (by simp)] at hcursor
  cases hcursor
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 1) (by simp)] at hcursor_1
  cases hcursor_1
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 2) (by simp)] at hcursor_2
  cases hcursor_2
  rw [nextCursor_withCpi (pid := pid) (cpiH := cpiH) hB (i := 3) (by simp)] at hcursor_3
  cases hcursor_3
  have hnd0 : ((txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg)[0]'(by simp [hSpLen])).isDup =
      false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.1.1
  have hnd1 : ((txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg)[1]'(by simp [hSpLen])).isDup =
      false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.1.2
  have hnd2 : ((txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg)[2]'(by simp [hSpLen])).isDup =
      false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.1.2
  have hnd3 : ((txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg)[3]'(by simp [hSpLen])).isDup =
      false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.1.2
  have hnd4 : ((txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg)[4]'(by simp [hSpLen])).isDup =
      false :=
    nonDup_of_marker_on_validInput hv (by simp [hSpLen]) hreq_1.2
  have hI0 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
      0) (by simp) hnd0
  have hI1 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
      1) (by simp) hnd1
  have hI2 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
      2) (by simp) hnd2
  have hI4 := serializeTx_slot_info c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
      4) (by simp) hnd4
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hI0 hI1 hI2 hI4
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hAdpOwn : (c.acctOrEmpty adp.key).owner = pid := by
    simp only [withCpi_readPubkey] at hreq_2
    rw [hI0.2.2.2.2.1, serializeTx_progId_eq c _ sg ix pid hB] at hreq_2
    exact hreq_2
  have hAdpSzEq : ({ serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid with
      cpiHandler := cpiH }).readU64
      (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0 +
        ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty adp.key).data.size := by
    rw [withCpi_readU64]
    exact hI0.2.2.2.2.2.2.1
  have hAdpVSz : validAdapterSize (c.acctOrEmpty adp.key).data.size.toUInt64 = true := by
    rw [hAdpSzEq] at hreq_3
    exact hreq_3
  have hAdpSzCases : (c.acctOrEmpty adp.key).data.size = 312 ∨
      (c.acctOrEmpty adp.key).data.size = 328 :=
    validAdapterSize_cases (by
        have := hI0.2.1
        omega) (by
        rw [hAdpSzEq] at hreq_3
        exact hreq_3)
  have hAdpMag : (readAdapter (c.acctOrEmpty adp.key).data).magic = MAGIC_ADAPTER := by
    simp only [withCpi_readU32] at hreq_4
    have hR := serializeTx_slot_readU32 c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 0 (by
        simp only [List.getElem_cons_zero]
        omega)
    simpa [readAdapter, AdpOff.magic] using hR.symm.trans hreq_4
  have hPercPin : percProg.key = (readAdapter (c.acctOrEmpty adp.key).data).percProg := by
    simp only [withCpi_readPubkey] at hreq_5
    have hR := serializeTx_slot_readPubkey c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 8 (by
        simp only [List.getElem_cons_zero]
        omega)
    simp only [List.getElem_cons_zero] at hR
    rw [hI4.2.2.2.1, show AdpOff.percProg = UInt64.ofNat 8 from rfl, hR] at hreq_5
    exact hreq_5
  have hMktPin : mkt.key = (readAdapter (c.acctOrEmpty adp.key).data).market := by
    simp only [withCpi_readPubkey] at hreq_6
    have hR := serializeTx_slot_readPubkey c (adp :: mkt :: feed :: oracPda :: percProg :: rest)
      sg ix pid hB (j := 0) (by simp) hnd0 40 (by
        simp only [List.getElem_cons_zero]
        omega)
    simp only [List.getElem_cons_zero] at hR
    rw [hI1.2.2.2.1, show AdpOff.market = UInt64.ofNat 40 from rfl, hR] at hreq_6
    exact hreq_6
  obtain ⟨⟨curSlot, curTs⟩, s1, hClk, hOk⟩ := step_bind hOk
  obtain ⟨hSlEq, _, hMemS1⟩ := getClockSlotAndTs_ok_of_serializeTx hClk
  have hTsEq : curTs = c.unixTimestamp := getClockSlotAndTs_ts_of_serializeTx hClk
  have hS1Sp : s1.stackSp = STACK_MEM_HI - 40 := getClockSlotAndTs_stackSp_of_serializeTx hClk
  have hS1Tr : s1.cpiTrace = [] := (cpiFree_getClockSlotAndTs _).1 _ _ hClk
  have hD0 := dataPtr_toNat_of_lt (a :=
      accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) (by omega)
  have hD2 := dataPtr_toNat_of_lt (a :=
      accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) (by omega)
  have hK2 := keyPtr_toNat_of_lt (a :=
      accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) (by omega)
  have hO2 := ownerPtr_toNat_of_lt (a :=
      accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) (by omega)
  have hS1U8 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat →
      s1.readU8 p = (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU8 p :=
    fun p hp => hMemS1 p hp
  have hS1U32 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 4 ≤ 2 ^ 64 →
      s1.readU32 p = (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU32 p :=
    fun p hp hnw => readU32_eq_of_inSpanNat hnw fun x hx =>
      hMemS1 x (by
        unfold inSpanNat at hx
        omega)
  have hS1U64 : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 8 ≤ 2 ^ 64 →
      s1.readU64 p = (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid).readU64 p :=
    fun p hp hnw => readU64_eq_of_inSpanNat hnw fun x hx =>
      hMemS1 x (by
        unfold inSpanNat at hx
        omega)
  have hS1Pk : ∀ p : Ptr, ACC_MEM_LO.toNat ≤ p.toNat → p.toNat + 32 ≤ 2 ^ 64 →
      readPubkey s1 p = readPubkey (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid) p :=
    fun p hp hnw => readPubkey_eq_of_inSpanNat hnw fun x hx =>
      hMemS1 x (by
        unfold inSpanNat at hx
        omega)
  have hAdpOffNat : ∀ off : Nat, off < 312 →
      (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) +
        UInt64.ofNat off).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0).toNat + 88 +
            off := by
    intro off hOff
    rw [UInt64.toNat_add, hD0, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  svm_symexec hOk
  obtain ⟨⟨rawBaseP, baseC⟩, s2, hPF, hOk⟩ := step_bind hOk
  dsimp only at hOk
  have hREqAndBC : ∃ baseConfOk,
      u = s1 ∧
      r = (UInt64.ofNat (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg).length,
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0,
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 1,
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2,
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 3,
        accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 4,
        UInt64.ofNat (c.acctOrEmpty adp.key).data.size, curSlot, curTs,
        s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.maxFeedAge),
        s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.maxConfBps),
        s1.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.feedType),
        s1.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.flags),
        s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.ewmaAlphaBps),
        s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.ewmaPrice),
        rawBaseP, baseC, baseConfOk) ∧
      (0 < rawBaseP → ∃ maxBaseC s4,
        mulDiv64 rawBaseP (s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.maxConfBps)) BPS_DEN s2 =
            .ok maxBaseC s4 ∧
        (baseConfOk = true ↔ baseC ≤ maxBaseC)) := by
    have hS2Eq : s2 = s1 := (parseOracleFeed_state_eq _ _ _ _ _ _ _ _ _ _).elim hPF
    have hLen0 : ({ serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid with
        cpiHandler := cpiH }).readU64
        (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0 +
          ABI.accDataLenOffset) = UInt64.ofNat (c.acctOrEmpty adp.key).data.size := hAdpSzEq
    rw [hLen0] at hOk
    split at hOk
    · rename_i hPos
      obtain ⟨maxBaseC, s4, hMul, hOk2⟩ := step_bind hOk
      have hS4Eq : s4 = s2 := ((LeanSVM.Math.mulDiv64_ok_iff ..).mp hMul).2.2
      split at hOk2
      · rename_i hLe
        cases hOk2
        exact ⟨true, hS4Eq.trans hS2Eq, rfl, fun _ => ⟨maxBaseC, u, hMul, ⟨fun _ => hLe, fun _ => rfl⟩⟩⟩
      · rename_i hNotLe
        cases hOk2
        exact ⟨false, hS4Eq.trans hS2Eq, rfl, fun _ => ⟨maxBaseC, u, hMul,
          ⟨fun hf => (Bool.false_ne_true hf).elim, fun hL => False.elim (hNotLe hL)⟩⟩⟩
    · rename_i hNotPos
      cases hOk
      exact ⟨false, hS2Eq, rfl, fun hPos => False.elim (hNotPos hPos)⟩
  obtain ⟨baseConfOk, hUEq, hREq, hBCIffRaw⟩ := hREqAndBC
  have hMaxAgeEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.maxFeedAge) =
      (readAdapter (c.acctOrEmpty adp.key).data).maxFeedAge := by
    have h1 := hS1U64 _ (by
        rw [hAdpOffNat 104 (by decide)]
        omega) (by
        rw [hAdpOffNat 104 (by decide)]
        omega)
    have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
        0) (by simp) hnd0 104 (by
      simp only [List.getElem_cons_zero]
      omega)
    simpa [readAdapter, AdpOff.maxFeedAge] using h1.trans h2
  have hMaxConfEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.maxConfBps) =
      (readAdapter (c.acctOrEmpty adp.key).data).maxConfBps := by
    have h1 := hS1U64 _ (by
        rw [hAdpOffNat 112 (by decide)]
        omega) (by
        rw [hAdpOffNat 112 (by decide)]
        omega)
    have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
        0) (by simp) hnd0 112 (by
      simp only [List.getElem_cons_zero]
      omega)
    simpa [readAdapter, AdpOff.maxConfBps] using h1.trans h2
  have hFtEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.feedType) =
      (readAdapter (c.acctOrEmpty adp.key).data).feedType := by
    have h1 := hS1U8 _ (by
        rw [hAdpOffNat 5 (by decide)]
        omega)
    have h2 := serializeTx_slot_readU8 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
        0) (by simp) hnd0 5 (by
      simp only [List.getElem_cons_zero]
      omega)
    simpa [readAdapter, AdpOff.feedType] using h1.trans h2
  have hAlphaEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.ewmaAlphaBps) =
      (readAdapter (c.acctOrEmpty adp.key).data).ewmaAlphaBps := by
    have h1 := hS1U64 _ (by
        rw [hAdpOffNat 288 (by decide)]
        omega) (by
        rw [hAdpOffNat 288 (by decide)]
        omega)
    have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
        0) (by simp) hnd0 288 (by
      simp only [List.getElem_cons_zero]
      omega)
    simpa [readAdapter, AdpOff.ewmaAlphaBps] using h1.trans h2
  have hEwmaEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.ewmaPrice) =
      (readAdapter (c.acctOrEmpty adp.key).data).ewmaPrice := by
    have h1 := hS1U64 _ (by
        rw [hAdpOffNat 296 (by decide)]
        omega) (by
        rw [hAdpOffNat 296 (by decide)]
        omega)
    have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
        0) (by simp) hnd0 296 (by
      simp only [List.getElem_cons_zero]
      omega)
    simpa [readAdapter, AdpOff.ewmaPrice] using h1.trans h2
  have hFlEq : s1.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.flags) =
      (readAdapter (c.acctOrEmpty adp.key).data).flags := by
    have h1 := hS1U8 _ (by
        rw [hAdpOffNat 7 (by decide)]
        omega)
    have h2 := serializeTx_slot_readU8 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
        0) (by simp) hnd0 7 (by
      simp only [List.getElem_cons_zero]
      omega)
    simpa [readAdapter, AdpOff.flags] using h1.trans h2
  have hPFOrig := hPF
  unfold parseOracleFeed at hPF
  svm_symexec hPF
  have hK2 := keyPtr_toNat_of_lt (a :=
      accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) (by omega)
  have hO2 := ownerPtr_toNat_of_lt (a :=
      accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) (by omega)
  have hFeedPin : feed.key = (readAdapter (c.acctOrEmpty adp.key).data).feedAccount := by
    have h1 := hS1Pk _ (by
        rw [hK2]
        omega) (by
        rw [hK2]
        omega)
    have h2 := hS1Pk _ (by
        rw [hAdpOffNat 72 (by decide)]
        omega) (by
        rw [hAdpOffNat 72 (by decide)]
        omega)
    have hR := serializeTx_slot_readPubkey c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
        0) (by simp) hnd0 72 (by
      simp only [List.getElem_cons_zero]
      omega)
    simp only [List.getElem_cons_zero] at hR
    rw [show AdpOff.feedAccount = UInt64.ofNat 72 from rfl, h1, h2, hI2.2.2.2.1, hR] at hreq_7
    exact hreq_7
  have hFeedOwnPin : (c.acctOrEmpty feed.key).owner = (readAdapter (c.acctOrEmpty adp.key).data).feedOwner := by
    have h1 := hS1Pk _ (by
        rw [hO2]
        omega) (by
        rw [hO2]
        omega)
    have h2 := hS1Pk _ (by
        rw [hAdpOffNat 128 (by decide)]
        omega) (by
        rw [hAdpOffNat 128 (by decide)]
        omega)
    have hR := serializeTx_slot_readPubkey c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
        0) (by simp) hnd0 128 (by
      simp only [List.getElem_cons_zero]
      omega)
    simp only [List.getElem_cons_zero] at hR
    rw [show AdpOff.feedOwner = UInt64.ofNat 128 from rfl, h1, h2, hI2.2.2.2.2.1, hR] at hreq_8
    exact hreq_8
  have hFeedLen : s1.readU64 (accPtr ACC_MEM_LO (txAccSpecs c
      (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2 + ABI.accDataLenOffset) =
      UInt64.ofNat (c.acctOrEmpty feed.key).data.size := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hP80 : (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2 +
        ABI.accDataLenOffset).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2).toNat + 80 :=
      u64_add_toNat_noWrap (by omega)
    exact (hS1U64 _ (by omega) (by omega)).trans hI2.2.2.2.2.2.2.1
  refine ⟨adp, mkt, feed, oracPda, percProg, rest, curTs, rawBaseP, baseC, baseConfOk, rfl,
    ⟨hnd0, hnd1, hnd2, hnd3, hnd4⟩, hUEq ▸ hS1Sp, hUEq ▸ hS1Tr,
    fun x hx => hUEq ▸ hMemS1 x hx,
    by rw [hREq, hSlEq, hMaxAgeEq, hMaxConfEq, hFtEq, hFlEq, hAlphaEq, hEwmaEq],
    hAdpOwn, hAdpVSz, hAdpMag, hPercPin, hMktPin, hFeedPin, hFeedOwnPin, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hFtLe, hClSz, hSbSz, _⟩ := parseOracleFeed_type_size_max hPFOrig
    rw [hFtEq] at hFtLe
    rw [hFtEq, hFeedLen, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
      have := hI2.2.1
      omega)] at hClSz hSbSz
    exact ⟨hFtLe, hClSz, hSbSz⟩
  · intro hPyth hPin
    rw [hFtEq, hPyth, hFlEq, (bne_iff_ne).mpr hPin, hSlEq, hTsEq] at hPFOrig
    obtain ⟨_, _, _, _, hFid1, _, _, _⟩ :=
      parseOracleFeed_pyth_slot_ok hB (j := 2) (by simp) hnd2 hMemS1 hPFOrig
    have h2 := hS1Pk _ (by
      rw [hAdpOffNat 160 (by decide)]
      omega) (by
      rw [hAdpOffNat 160 (by decide)]
      omega)
    have hRA := serializeTx_slot_readPubkey c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB
      (j := 0) (by simp) hnd0 160 (by
        simp only [List.getElem_cons_zero]
        omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, readPythV2] at hFid1 hRA
    rw [show AdpOff.feedId = UInt64.ofNat 160 from rfl, h2, hRA] at hFid1
    exact hFid1 trivial
  · intro hPyth hNoHybOrPos
    rw [hFtEq, hPyth, hFlEq, hMaxAgeEq, hSlEq, hTsEq] at hPFOrig
    obtain ⟨_, hSz, hDisc, hVl, _, hPrPos, hPrSign, hDisj⟩ :=
      parseOracleFeed_pyth_slot_ok hB (j := 2) (by simp) hnd2 hMemS1 hPFOrig
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hSz hDisc hVl hPrPos hPrSign hDisj
    rcases hDisj with ⟨hP0, _, hAllowT, _⟩ | ⟨hFresh, hScale, hPPos, _⟩
    · rcases hNoHybOrPos with hNoHyb | hPosRaw
      · rw [hNoHyb] at hAllowT
        exact False.elim (by cases hAllowT)
      · rw [hP0] at hPosRaw
        exact False.elim (UInt64.lt_irrefl 0 hPosRaw)
    · obtain ⟨maxBaseC, s4, hMul, hBCR⟩ := hBCIffRaw hPPos
      have hM := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hMul
      rw [hMaxConfEq] at hM
      refine ⟨hSz, hDisc, hVl, hPrPos, hPrSign, hFresh, hScale, ?_⟩
      rw [hBCR, UInt64.le_iff_toNat_le, hM.2.1]
  · intro hCust hNoHybOrPos
    rw [hFtEq, hCust] at hPF
    simp only [beq_self_eq_true, ↓reduceIte] at hPF
    svm_symexec hPF
    have hFeedSzGe : FeedOff.size.toNat ≤ (c.acctOrEmpty feed.key).data.size := by
      rw [hFeedLen] at hreq_9
      have hT := UInt64.le_iff_toNat_le.mp hreq_9
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by
          have := hI2.2.1
          omega)] at hT
      exact hT
    have hFOff : ∀ off : Nat, off < 32 →
        (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) +
            UInt64.ofNat off).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2).toNat + 88 +
              off := by
      intro off hOff
      rw [UInt64.toNat_add, hD2, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hFSz32 : FeedOff.size.toNat = 32 := rfl
    have hFMag : (readCustomFeed (c.acctOrEmpty feed.key).data).magic = MAGIC_FEED := by
      have h1 := hS1U32 _ (by
          rw [hFOff 0 (by decide)]
          omega) (by
          rw [hFOff 0 (by decide)]
          omega)
      have h2 := serializeTx_slot_readU32 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
          2) (by simp) hnd2 0 (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      simpa [readCustomFeed, FeedOff.magic] using (h1.trans h2).symm.trans hreq_10
    have hFPriceEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
        (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) + FeedOff.price) =
        (readCustomFeed (c.acctOrEmpty feed.key).data).price := by
      have h1 := hS1U64 _ (by
          rw [hFOff 8 (by decide)]
          omega) (by
          rw [hFOff 8 (by decide)]
          omega)
      have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
          2) (by simp) hnd2 8 (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      simpa [readCustomFeed, FeedOff.price] using h1.trans h2
    have hFConfEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
        (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) + FeedOff.conf) =
        (readCustomFeed (c.acctOrEmpty feed.key).data).conf := by
      have h1 := hS1U64 _ (by
          rw [hFOff 16 (by decide)]
          omega) (by
          rw [hFOff 16 (by decide)]
          omega)
      have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
          2) (by simp) hnd2 16 (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      simpa [readCustomFeed, FeedOff.conf] using h1.trans h2
    have hFSlotEq : s1.readU64 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
        (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 2) + FeedOff.publishSlot) =
        (readCustomFeed (c.acctOrEmpty feed.key).data).publishSlot := by
      have h1 := hS1U64 _ (by
          rw [hFOff 24 (by decide)]
          omega) (by
          rw [hFOff 24 (by decide)]
          omega)
      have h2 := serializeTx_slot_readU64 c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid hB (j :=
          2) (by simp) hnd2 24 (by
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        omega)
      simpa [readCustomFeed, FeedOff.publishSlot] using h1.trans h2
    split at hPF
    · rcases hNoHybOrPos with hNoHyb | hPosRaw
      · have hHybFalse : ((s1.readU8 (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c
            (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg) 0) + AdpOff.flags)
            &&& FLAG_HYBRID_AH) != 0) = false := by
          rw [hFlEq, hNoHyb]
          rfl
        simp only [hHybFalse, Bool.false_eq_true, ↓reduceIte, SolanaM.fail, Bind.bind, SolanaM.bind] at hPF
        cases hPF
      · split at hPF
        · cases hPF
          exact False.elim (UInt64.lt_irrefl 0 hPosRaw)
        · cases hPF
    · rename_i hNotStale
      svm_symexec hPF
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
        Classical.not_not] at hNotStale
      have hPubLe : (readCustomFeed (c.acctOrEmpty feed.key).data).publishSlot ≤ c.slot := by
        simpa [hSlEq, hFSlotEq] using hNotStale.1
      have hAgeLe : c.slot - (readCustomFeed (c.acctOrEmpty feed.key).data).publishSlot ≤
          (readAdapter (c.acctOrEmpty adp.key).data).maxFeedAge := by
        simpa [hSlEq, hFSlotEq, hMaxAgeEq] using hNotStale.2
      have hPrPos : 0 < (readCustomFeed (c.acctOrEmpty feed.key).data).price :=
        hFPriceEq ▸ hreq_11.1
      have hPrMax : (readCustomFeed (c.acctOrEmpty feed.key).data).price ≤ MAX_PRICE :=
        hFPriceEq ▸ hreq_11.2
      have hRawEq : rawBaseP = (readCustomFeed (c.acctOrEmpty feed.key).data).price := by
        rw [← hFPriceEq]
        exact congrArg Prod.fst hret
      have hConfValEq : baseC = (readCustomFeed (c.acctOrEmpty feed.key).data).conf := by
        rw [← hFConfEq]
        exact congrArg Prod.snd hret
      obtain ⟨maxBaseC, s4, hMul, hBCR⟩ := hBCIffRaw (hRawEq ▸ hPrPos)
      have hM := (LeanSVM.Math.mulDiv64_ok_iff ..).mp hMul
      rw [hRawEq, hMaxConfEq] at hM
      refine ⟨hFeedSzGe, hFMag, hPubLe, hAgeLe, hPrPos, hPrMax, hRawEq, ?_⟩
      rw [hBCR, hConfValEq, UInt64.le_iff_toNat_le, hM.2.1]

private theorem crank_fails_before_cpi
    {c : Chain} {pid : Pubkey} {adp mkt feed oracPda percProg : TxAccMeta}
    {rest : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {cpiH : VerifyCpiHandler}
    (hB : AgaveTxBounds c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix)
    (hPos : 0 < ix.size) (hOp1 : byteArrayRead ix 0 = 1)
    (hBad :
      let a0 := readAdapter (c.acctOrEmpty adp.key).data
      let fd := (c.acctOrEmpty feed.key).data
      let f0 := readCustomFeed fd
      let p0 := readPythV2 fd
      percProg.key ≠ a0.percProg ∨
      mkt.key ≠ a0.market ∨
      feed.key ≠ a0.feedAccount ∨
      (c.acctOrEmpty feed.key).owner ≠ a0.feedOwner ∨
      (a0.feedType = FEED_CUSTOM ∧ (a0.flags &&& FLAG_HYBRID_AH) = 0 ∧
        (c.slot < f0.publishSlot ∨
         a0.maxFeedAge < c.slot - f0.publishSlot ∨
         f0.price.toNat * a0.maxConfBps.toNat / BPS_DEN.toNat < f0.conf.toNat)) ∨
      (a0.feedType = FEED_PYTH_V2 ∧ (a0.flags &&& FLAG_HYBRID_AH) = 0 ∧
        (fd.size < PythOff.minSize.toNat ∨
         p0.disc ≠ DISC_PYTH_V2 ∨
         p0.verLevel ≠ 1 ∨
         ((a0.flags &&& FLAG_PIN_FID) ≠ 0 ∧ p0.feedId ≠ a0.feedId) ∨
         p0.rawPrice = 0 ∨ (p0.rawPrice >>> 63) ≠ 0 ∨
         ¬ pythFreshOk p0 c.slot c.unixTimestamp a0.maxFeedAge ∨
         ∃ feedP feedC, pythScaleOk p0.rawPrice p0.rawConf p0.rawExpo feedP feedC ∧
           feedP.toNat * a0.maxConfBps.toNat / BPS_DEN.toNat < feedC.toNat))) :
    ∃ e t, adapterDispatchWith c pid (adp :: mkt :: feed :: oracPda :: percProg :: rest)
      sg ix cpiH = .err e t ∧ t.cpiTrace = [] := by
  let ms := adp :: mkt :: feed :: oracPda :: percProg :: rest
  let s0 := { serializeTx c ms sg ix pid with cpiHandler := cpiH }
  have hD := dispatch_with_eq_op (pid := pid) (cpiH := cpiH) hB hPos
  simp only [hOp1, show (1 : UInt8) ≠ 0 by decide, beq_iff_eq, ↓reduceIte] at hD
  unfold adapterDispatchWith
  rw [hD, handleCrank_eq_pre_bind_post]
  cases hPre : crankCorePre ACC_MEM_LO
      { serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid with
        cpiHandler := cpiH } with
  | err e t =>
    exact ⟨e, t, by simp [Bind.bind, SolanaM.bind, hPre],
      (cpiFree_crankCorePre ACC_MEM_LO _).2 e t hPre⟩
  | ok r u =>
    have huTr : u.cpiTrace = [] := (cpiFree_crankCorePre ACC_MEM_LO _).1 r u hPre
    obtain ⟨adp', mkt', feed', _, percProg', _, curTs, rawBaseP, baseC, baseConfOk, hMs,
      _, _, _, _, hREq, _, _, _,
      hPerc, hMkt, hFeed, hFeedOwn, _, hPythFid, hPythFull, hCust⟩ := crankCorePre_ok_facts hB hPre
    simp only [List.cons.injEq] at hMs
    obtain ⟨rfl, rfl, rfl, _, rfl, _⟩ := hMs
    rcases hBad with hBadP | hBadM | hBadF | hBadO | ⟨hC, hNH, hBadCF⟩ | ⟨hP, hNH, hBadPF⟩
    · exact False.elim (hBadP hPerc)
    · exact False.elim (hBadM hMkt)
    · exact False.elim (hBadF hFeed)
    · exact False.elim (hBadO hFeedOwn)
    · obtain ⟨_, _, hPub, hAge, _, _, _, hBCIff⟩ := hCust hC (Or.inl hNH)
      rcases hBadCF with hBadSl | hBadAge | hBadConf
      · exact False.elim (absurd (UInt64.lt_of_lt_of_le hBadSl hPub) (UInt64.lt_irrefl _))
      · exact False.elim (absurd (UInt64.lt_of_lt_of_le hBadAge hAge) (UInt64.lt_irrefl _))
      · have hBCF : baseConfOk = false := by
          cases hB0 : baseConfOk
          · rfl
          · have hLe := hBCIff.mp hB0
            omega
        have hHybF : (((readAdapter (c.acctOrEmpty adp.key).data).flags &&& FLAG_HYBRID_AH) != 0) = false := by
          rw [hNH]
          rfl
        refine ⟨OErr.feedWideConf, u, ?_, huTr⟩
        simp only [Bind.bind, SolanaM.bind, hPre, hREq]
        unfold crankCorePost
        dsimp only
        simp only [hHybF, hBCF, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          SolanaM.fail, Pure.pure, SolanaM.pure, Bind.bind, SolanaM.bind]
    · obtain ⟨hSz, hDisc, hVl, hPrPos, hPrSign, hFresh, hScale, hBCIff⟩ := hPythFull hP (Or.inl hNH)
      rcases hBadPF with hBadSz | hBadDisc | hBadVl | ⟨hPin, hBadFid⟩ | hPr0 | hPrS | hNotFr |
          ⟨fp, fc, hSc2, hBadC⟩
      · omega
      · exact False.elim (hBadDisc hDisc)
      · exact False.elim (hBadVl hVl)
      · exact False.elim (hBadFid (hPythFid hP hPin))
      · rw [hPr0] at hPrPos
        exact False.elim (UInt64.lt_irrefl 0 hPrPos)
      · exact False.elim (hPrS hPrSign)
      · exact False.elim (hNotFr hFresh)
      · obtain ⟨rfl, rfl⟩ := pythScaleOk_unique hScale hSc2
        have hBCF : baseConfOk = false := by
          cases hB0 : baseConfOk
          · rfl
          · have hLe := hBCIff.mp hB0
            omega
        have hHybF : (((readAdapter (c.acctOrEmpty adp.key).data).flags &&& FLAG_HYBRID_AH) != 0) = false := by
          rw [hNH]
          rfl
        refine ⟨OErr.feedWideConf, u, ?_, huTr⟩
        simp only [Bind.bind, SolanaM.bind, hPre, hREq]
        unfold crankCorePost
        dsimp only
        simp only [hHybF, hBCF, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          SolanaM.fail, Pure.pure, SolanaM.pure, Bind.bind, SolanaM.bind]

theorem adapterCrankRejectsStaleOrBadFeed_proved : AdapterCrankRejectsStaleOrBadFeed := by
  dsimp only [AdapterCrankRejectsStaleOrBadFeed]
  intro c pid adp mkt feed oracPda percProg rest sg ix cpiH hB hPos hOp1 hBad
  obtain ⟨e, t, hErr, hTr⟩ := crank_fails_before_cpi (pid := pid) (cpiH := cpiH) hB hPos hOp1 hBad
  obtain ⟨eD, tD, hErrD, _⟩ := crank_fails_before_cpi (pid := pid) (cpiH := defaultCpiHandler) hB hPos hOp1 hBad
  have hDef : Percolator.OracleAdapter.dispatch ACC_MEM_LO
      (serializeTx c (adp :: mkt :: feed :: oracPda :: percProg :: rest) sg ix pid) = .err eD tD := by
    simpa [adapterDispatchWith, serializeTx] using hErrD
  exact ⟨⟨e, t, hErr, hTr⟩, exec_err_accts hDef⟩

/-- `mulDiv64Ceil` succeeds without touching the state. -/
private theorem mulDiv64Ceil_state {a b d q : UInt64} {s t : SvmState} (h : LeanSVM.Math.mulDiv64Ceil a b d s = .ok q t) : t = s := by
  have pure_state : ∀ {x : UInt64} {u : SvmState}, (Pure.pure x : SolanaM UInt64) u = .ok q t → t = u := fun h => by cases h; rfl
  have add_state : ∀ {x : UInt64} {u : SvmState}, checkedAdd64 x 1 u = .ok q t → t = u := fun {x u} h => ((checkedAdd64_ok_iff ..).mp h).2.2.2
  unfold LeanSVM.Math.mulDiv64Ceil at h
  obtain ⟨_, s0, h0, h5⟩ := step_bind h
  clear h
  have h0' : s0 = s := by
    simp only [SolanaM.require] at h0
    split at h0 <;> cases h0
    rfl
  subst h0'
  split at h5
  · exact pure_state h5
  · obtain ⟨q0, s1, h1, h6⟩ := step_bind h5
    clear h5
    obtain ⟨_, _, rfl⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp h1
    repeat' split at h6
    all_goals first | exact pure_state h6 | exact add_state h6

/-- `wholeFunding` leaves the state alone, sends exactly `fundingSent` and never more than was due. -/
theorem oa_wholeFunding_ok_facts {sign : UInt8} {f oiL oiS rL rS r : UInt64} {s t : SvmState} (hsp : 8 ≤ s.stackSp.toNat)
    (h : wholeFunding sign f oiL oiS rL rS s = .ok r t) :
    t = s ∧ r.toNat ≤ f.toNat ∧ r.toNat = Percolator.Oracles.Audit.fundingSent sign f oiL oiS rL rS := by
  have pay : ∀ {oi raw g q : UInt64} {u v : SvmState},
      (if (decide (raw ≤ oi) || oi == 0) = true then Pure.pure g
        else LeanSVM.Math.mulDiv64 oi g raw >>= fun p => LeanSVM.Math.mulDiv64 p raw oi : SolanaM UInt64) u = .ok q v →
      v = u ∧ q.toNat ≤ g.toNat ∧
        q.toNat = if raw ≤ oi ∨ oi = 0 then g.toNat else oi.toNat * g.toNat / raw.toNat * raw.toNat / oi.toNat := by
    intro oi raw g q u v h
    have hc : ((decide (raw ≤ oi) || oi == 0) = true) ↔ (raw ≤ oi ∨ oi = 0) := by simp
    split at h
    · rename_i h0
      cases h
      exact ⟨rfl, Nat.le_refl _, (if_pos (hc.mp h0)).symm⟩
    · rename_i h0
      obtain ⟨p, u1, h1, h2⟩ := step_bind h
      obtain ⟨_, hp, rfl⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp h1
      obtain ⟨_, hq, rfl⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp h2
      exact ⟨rfl, hq ▸ hp ▸ Nat.div_le_of_le_mul (Nat.div_mul_le_self ..), by rw [if_neg (mt hc.mpr h0), hq, hp]⟩
  have sides : ∀ {oiP rP oiR rR : UInt64},
      (do let got ← if rR <= oiR || oiR == 0 then pure f else LeanSVM.Math.mulDiv64Ceil (← LeanSVM.Math.mulDiv64 oiR f rR) rR oiR
          if rP <= oiP || oiP == 0 then return got else LeanSVM.Math.mulDiv64 (← LeanSVM.Math.mulDiv64 oiP got rP) rP oiP : SolanaM UInt64) s = .ok r t →
      t = s ∧ r.toNat ≤ f.toNat ∧
        r.toNat = (let got := if rR ≤ oiR ∨ oiR = 0 then f.toNat
            else (oiR.toNat * f.toNat / rR.toNat * rR.toNat + oiR.toNat - 1) / oiR.toNat
          if rP ≤ oiP ∨ oiP = 0 then got else oiP.toNat * got / rP.toNat * rP.toNat / oiP.toNat) := by
    intro oiP rP oiR rR h
    have hc : ((decide (rR ≤ oiR) || oiR == 0) = true) ↔ (rR ≤ oiR ∨ oiR = 0) := by simp
    dsimp only at h ⊢
    split at h
    · rename_i h0
      obtain ⟨g, u1, h1, h2⟩ := step_bind h
      cases h1
      rw [if_pos (hc.mp h0)]
      exact pay h2
    · rename_i h0
      obtain ⟨m, u1, h1, h6⟩ := step_bind h
      clear h
      obtain ⟨hr, hm, rfl⟩ := (LeanSVM.Math.mulDiv64_ok_iff ..).mp h1
      obtain ⟨g, u2, h2, h3⟩ := step_bind h6
      have hst := mulDiv64Ceil_state h2
      obtain ⟨ho, hg, _⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec _ _ _ _ _ _ hsp h2
      subst hst
      obtain ⟨hv, hle, hEq⟩ := pay h3
      rw [if_neg (mt hc.mpr h0), ← hm, ← hg]
      refine ⟨hv, Nat.le_trans hle ?_, hEq⟩
      have h4 : oiR.toNat * f.toNat / rR.toNat * rR.toNat ≤ oiR.toNat * f.toNat := Nat.div_mul_le_self ..
      rw [hg, hm, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ho, Nat.succ_mul, Nat.mul_comm f.toNat]
      omega
  unfold wholeFunding at h
  split at h
  · rename_i h0
    cases h
    refine ⟨rfl, Nat.le_refl _, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
    unfold Percolator.Oracles.Audit.fundingSent
    rcases h0 with rfl | ⟨hL, hS⟩
    · have hz : ∀ n : Nat, (n - 1) / n = 0 := fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rfl
        · exact Nat.div_eq_of_lt (by omega)
      simp [hz]
    · simp [hL, hS]
  · unfold Percolator.Oracles.Audit.fundingSent
    cases hs : sign == 0 <;> rw [hs] at h
    · rw [if_neg (by simpa using hs)]
      exact sides h
    · rw [if_pos (by simpa using hs)]
      exact sides h

theorem oa_crankStepAndFunding_ok_facts
    {oldP feedPrice rawMaxMove rawFundBps mktFundCfg prem curSlot lastSlot maxStale : UInt64} {isEmpty : Bool}
    {newP : UInt64} {fundSign : UInt8} {fundK : UInt64} {s s' : SvmState}
    (h : crankStepAndFunding oldP feedPrice rawMaxMove rawFundBps mktFundCfg prem curSlot lastSlot maxStale isEmpty s =
      .ok (newP, fundSign, fundK) s') :
    s' = s ∧
    (isEmpty = true → newP = feedPrice ∧ fundK = 0) ∧
    (isEmpty = false → 1 ≤ oldP →
      let moveDen :=
        if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN
      oldP.toNat + oldP.toNat * rawMaxMove.toNat / moveDen.toNat < 2 ^ 64 →
      let diff := if newP ≥ oldP then newP.toNat - oldP.toNat else oldP.toNat - newP.toNat
      diff * K_SCALE.toNat + fundK.toNat ≤ oldP.toNat * rawMaxMove.toNat / moveDen.toNat * K_SCALE.toNat) := by
  obtain ⟨hS, hEmp, hBud, hNp⟩ := crankStepAndFunding_ok h
  refine ⟨hS, hEmp, fun hE hOld1 => ?_⟩
  subst hE
  dsimp only at hBud hNp ⊢
  intro hNW
  have hK : K_SCALE.toNat = 10000 := rfl
  have hR := UInt64.toNat_ofNat' (n := oldP.toNat * rawMaxMove.toNat /
    (if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN).toNat - (fundK.toNat + 9_999) / 10_000)
  rw [Nat.mod_eq_of_lt (by omega)] at hR
  have hD := crankStepPriceU64_diff (targetP := feedPrice) hOld1 (room := UInt64.ofNat (oldP.toNat * rawMaxMove.toNat /
    (if curSlot == lastSlot + 1 && rawMaxMove > 1 then 2 * BPS_DEN else BPS_DEN).toNat -
      (fundK.toNat + 9_999) / 10_000)) (by
    rw [hR]
    omega)
  rw [← hNp, hR] at hD
  rw [hK]
  omega

end Percolator.Oracles.Proofs
