# Formal Proof Statements for `Companions.PoolOracle` (v2)

The pure-function proofs in `Companions.PoolOracleModel` and `Companions.PoolOracleVerify` (`layout_valid`, `spreadOkU_eq`, `median3U_eq`, `limitU_eq`, `countedDepthU_eq`, `countedDepthN_two_le`, `capOfUsdU_eq`, `compiled_cap_below_lp90_attack_cost`) already compile with zero `sorry`. Below are the **full-program / handler-level Lean 4 theorem statements** that should be proved before mainnet deployment (not yet proved in this prototype).

## 1. Fee Config & Multi-Pool Isolation

```lean
/-- Mandatory config fail-closed: on Raydium CPMM (`dex = 1`) and Raydium CLMM (`dex = 2`),
    `decodeDexLayout` never succeeds with a non-zero `outFeeBp` unless `aux.key` equals the pool's
    embedded `amm_config` pubkey (`d + 8` or `d + 9`), owned by the matching DEX program, and `outFeeBp`
    equals the exact on-chain fee rate divided by 100. -/
theorem decodeDexLayout_fee_from_own_config
    (s s' : SvmState) (pool aux : AccountView) (cfg : Ptr) (dex : UInt8)
    (hdex : dex = DEX_RAY_CPMM ∨ dex = DEX_RAY_CLMM)
    (hok : decodeDexLayout pool aux cfg s = .ok () s')
    (hvalid : (s'.readU64 (cfg + RScr.metaFlags) &&& 8) = 0) :
    pubkeyEqAt s (AccountView.keyPtr aux)
      (AccountView.dataPtr pool + if dex = DEX_RAY_CPMM then 8 else 9) ∧
    s'.readU64 (cfg + RScr.outFeeBp) = expectedConfigFeeBp s aux dex

/-- Caller forgery cannot fake-kill a live pool: if a caller passes a wrong pool, vault, or
    mandatory config pubkey to `readPoolCore`, execution reverts with `POErr.badPool`, `badVault`,
    `badFeeCfg`, or `badGlobal` rather than returning `Dead.closed`. -/
theorem readPoolCore_pubkey_forgery_reverts
    (s : SvmState) (pool va vb aux : AccountView) (cfg : Ptr)
    (hbad : ¬ pubkeyEqAt s (AccountView.keyPtr pool) (cfg + RScr.poolKey) ∨
            (validPoolLayout s pool cfg ∧
              (¬ pubkeyEqAt s (AccountView.keyPtr va) (expectedVaultA s pool cfg) ∨
               ¬ pubkeyEqAt s (AccountView.keyPtr vb) (expectedVaultB s pool cfg) ∨
               ¬ auxKeyMatches s pool aux cfg))) :
    ∃ e ∈ [POErr.badPool, POErr.badVault, POErr.badFeeCfg, POErr.badGlobal],
      (readPoolCore pool va vb aux cfg s).1 = .error e
```

## 2. Depth, Tick-Array Walk & Anti-Overwrite

```lean
/-- Single-pass prefix-sum equivalence for downward CLMM/Whirlpool tick walk:
    for any sequence of signed net liquidity deltas `nets` at ascending ticks `loB ≤ t_1 < ... < t_m ≤ curB`,
    `clamp0(curL - (pref - minPref))` equals the exact minimum liquidity visited when walking
    descending from `curB` down to `loB` subtracting `net_k` at each tick. -/
theorem downward_walk_prefix_eq_exact_min
    (curL : Nat) (nets : List Int)
    (hnonneg : ∀ k ≤ nets.length, (curL : Int) - (nets.drop k).sum ≥ 0) :
    let prefs := nets.scanl (· + ·) 0
    let total := nets.sum
    let minPref := prefs.foldl min 0
    Int.toNat (max 0 ((curL : Int) - (total - minPref))) =
    (List.range (nets.length + 1)).foldl
      (fun acc k => min acc (Int.toNat ((curL : Int) - (nets.drop k).sum))) curL

/-- Completeness of `UpdateDepth` tick-array verification:
    if `handleUpdateDepth` succeeds on pool `poolIdx`, then:
    (1) the transaction is standalone (only `PoolOracle` + optional `ComputeBudget`),
    (2) `numTa` equals the exact number of contiguous tick arrays covering `[curTick - 2232, curTick + 2232]`,
    (3) every tick array `k` has `startTick = expLo + k * arraySpan` and belongs to `pool`
        (or is proven uninitialized by Raydium's on-chain `tick_array_bitmap` bit = 0). -/
theorem handleUpdateDepth_whole_and_standalone
    (s s' : SvmState) (input scratch : Ptr)
    (hok : handleUpdateDepth input scratch s = .ok () s') :
    StandaloneTx s input ∧
    ContiguousBandCovered s input ∧
    s'.readU64 (feedPtr s + FeedOff.walkedSlot + poolIdx * 8) = clockSlot s

/-- `Crank` never inflates CLMM/Whirlpool depth above a fresh `UpdateDepth` walk,
    and uses `0` if the walk is absent or older than `DEPTH_WALK_TTL`. -/
theorem crank_never_overwrites_walked_depth
    (s s' : SvmState) (fd : Ptr) (idx spotDep nowSlot : UInt64)
    (hclmm : isWalkedDex (s.readU8 (poolEnt fd idx + PoolOff.dex)) = true)
    (hok : effectivePoolDepth fd idx spotDep nowSlot s = .ok eff s') :
    eff ≤ spotDep ∧
    (let wSlot := s.readU64 (fd + FeedOff.walkedSlot + (idx &&& 3) * 8)
     let wDep  := s.readU64 (fd + FeedOff.walkedDepth + (idx &&& 3) * 8)
     if wSlot = 0 ∨ nowSlot < wSlot ∨ nowSlot - wSlot > DEPTH_WALK_TTL
     then eff = 0 else eff ≤ wDep)

/-- Zeno-freeze absence: if `low1h > prevMin` and `nowTs - rampTs ≥ ceil(36_000 / low1h)`,
    `updateDepthAndCap` strictly increases `minHourDepthUsd`; whenever `step = 0`, `depthRampTs`
    is preserved unchanged so elapsed time accumulates until `step ≥ 1`. -/
theorem updateDepthAndCap_no_zeno_freeze
    (s s' : SvmState) (fd : Ptr) (countedDepth minFeeBp nowTs : UInt64)
    (hok : updateDepthAndCap fd countedDepth minFeeBp nowTs s = .ok () s')
    (hgrow : low1h s' > s.readU64 (fd + FeedOff.minHourDepthUsd))
    (hzero : (low1h s' * min (nowTs - s.readU64 (fd + FeedOff.depthRampTs)) 3600) / 36000 = 0) :
    s'.readU64 (fd + FeedOff.depthRampTs) = s.readU64 (fd + FeedOff.depthRampTs)
```

## 3. Liveness, Outlier-Immune Confidence & Sustained Revival

```lean
/-- Single bad/closed/overflowed pool does not halt a 3-pool `Crank`:
    if pools `a, b` are healthy and within `maxSpreadBps`, and pool `c` has correct pinned pubkeys
    but arbitrary on-chain failure (closed owner, truncated data, `px = 0`, `px > MAX_PRICE`,
    u384 overflow, frozen vault, emptied vault, or disallowed Token-2022 extension),
    then `handleCrank` succeeds and records `(px_a + px_b) / 2` into the ring. -/
theorem three_pool_survives_one_corrupt_or_closed_pool
    (s : SvmState) (input scratch : Ptr)
    (h3 : numPools s = 3) (hhealthy : TwoPoolsHealthyAndWithinSpread s)
    (hkeys : ThirdPoolKeysPinned s) :
    ∃ s', handleCrank input scratch s = .ok () s' ∧
          s'.readU8 (feedPtr s + FeedOff.liveMask) ≠ 0

/-- Trimmed confidence immunity to 1-slot outlier:
    on any sorted ring of `n ≥ 5` samples where `n - 1` samples lie in `[L, U]` and 1 sample is an
    arbitrary outlier `x ∈ [1, MAX_PRICE]`, `trimmedConfU` is bounded by `(U - L) / 2` regardless of `x`. -/
theorem trimmedConf_single_outlier_immune
    (xs : List Nat) (L U x : Nat) (hn : xs.length ≥ 4)
    (hbound : ∀ y ∈ xs, L ≤ y ∧ y ≤ U) :
    let sorted := (x :: xs).mergeSort (· ≤ ·)
    (sorted[sorted.length - 2]! - sorted[1]!) / 2 ≤ (U - L) / 2

/-- Sustained real-depth revival guard:
    a dead pool `idx` on a 3-pool feed cannot transition to `deadSinceSlot = 0` (live vote)
    unless it has observed `≥ REVIVE_MIN_HITS` (`10`) consecutive cranks spanning `≥ REVIVE_SLOTS`
    (`300`) slots, each with `deadCode = Dead.alive` and `effDepth ≥ max(10_000, minHourDepth / 4)`. -/
theorem revival_requires_time_hits_and_real_depth
    (s s' : SvmState) (fd : Ptr) (idx deadCode effDepth nowSlot : UInt64)
    (h3 : s.readU8 (fd + FeedOff.numPools) = 3)
    (hwasDead : s.readU64 (poolEnt fd idx + PoolOff.deadSinceSlot) ≠ 0)
    (hok : updatePoolLife fd idx deadCode effDepth nowSlot s = .ok true s') :
    deadCode = Dead.alive ∧
    effDepth ≥ max REVIVE_MIN_DEPTH_USD (s.readU64 (fd + FeedOff.minHourDepthUsd) / 4) ∧
    (s.readU64 (poolEnt fd idx + PoolOff.deadSinceSlot) >>> 63) = 1 ∧
    nowSlot - (s.readU64 (poolEnt fd idx + PoolOff.deadSinceSlot) &&& 0x7FFFFFFFFFFFFFFF) ≥ REVIVE_SLOTS ∧
    s.readU64 (fd + FeedOff.reviveHits + (idx &&& 3) * 8) + 1 ≥ REVIVE_MIN_HITS
```

## 4. Token-2022 Soundness & 90%-LP Economic Dominance

```lean
/-- Token-2022 mint & vault extension soundness:
    (a) `handleInitFeed` rejects any pool whose base or quote mint carries any disallowed Token-2022
        mint extension (`TransferFeeConfig`, `TransferHook`, `Pausable`, `ScaledUiAmount`,
        `PermanentDelegate`, `InterestBearingConfig`, `NonTransferable`, `Confidential*`,
        `PermissionedBurn`, or unknown `ty ≥ 28`), or whose on-chain `decimals` differs from config.
    (b) `readVaultSoft` maps any Token-2022 vault carrying `TransferFeeAmount`, `TransferHookAccount`,
        `PausableAccount`, `NonTransferableAccount`, `Confidential*`, or malformed TLV to `Dead.badToken`. -/
theorem token2022_disallowed_mint_rejected_at_init
    (s : SvmState) (acc : AccountView) (ty : UInt16)
    (hbad : isDisallowedMintExt ty = true) (hhas : MintHasTlvExt s acc ty) :
    ∃ s', checkSafeMint acc s = .error POErr.badMint s'

theorem token2022_disallowed_vault_marked_badToken
    (s s' : SvmState) (v : AccountView) (expKey expMint : Ptr) (ty : UInt16)
    (hkey : pubkeyEqAt s (AccountView.keyPtr v) expKey)
    (hbad : isDisallowedVaultExt ty = true) (hhas : VaultHasTlvExt s v ty)
    (hok : readVaultSoft v expKey expMint s = .ok (amt, dead) s') :
    amt = 0 ∧ dead = Dead.badToken

/-- 90%-LP economic dominance (already proved for `capOfUsdU` in `PoolOracleVerify.lean`):
    for all `D ≤ 10^15`, `feeBp ≤ 25`, `kNeed = (minSamples + 1) / 2 ≤ 4`,
    `25 * 10_000 * capOfUsdU(D, feeBp, kNeed) ≤ kNeed * feeBp * D`, which strictly dominates
    both 90%-LP keep-in double-swing and 90%-LP withdraw-then-push-10% strategies across all 6 DEXes. -/
-- Proved in Companions.PoolOracleVerify.compiled_cap_below_lp90_attack_cost (zero sorry).
```
