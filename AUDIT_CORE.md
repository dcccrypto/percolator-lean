# Human Auditor's Guide to the Typed Core (`percolator-lean` v2)

> **Purpose:** This guide maps every struct, byte offset and instruction handler of the Core on-chain program,
> and every internal kernel that has one, to the statement that specifies it, and says how strong each
> statement is. Kernels without a spec are listed by name in §3. The Core is
> `4,529` lines: [`Layout.lean`](Percolator/Layout.lean) (`468`) plus the program files of
> [`Percolator/Core/`](Percolator/Core/) (`4,061`; without `Audit/`, `Abi/`, `Proofs/` and `Check.lean`).
>
> **What the proofs give you, and what they do not.** For each of the 21 live handlers there is a
> **backward spec**: *a successful run passed these guards and made these writes*. Whole-trace invariants of the
> compiled Core take the interface `WaveHandlers`, which `core_wave_handlers` proves for all 21 handlers (§4), and
> [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218) and
> [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L221) prove `MktInsStepLaw` and
> `MktBufStepLaw` across all 21 opcodes. `WaveHandlers` covers the SPL v1 Core trace invariants; the Token-2022 trace
> theorems are conditional on the separate interface `Token2022HandlerPres` (G11), which is not constructed. User
> promises such as flat-cash exit are proved on an abstract `CoreWorld` model that compiled Core is not yet shown to
> refine (while the 6-program `Percolator6World` compiled refinement in
> [`Promise6ProgCompiledRefinement`](Percolator/Verify/Promise6ProgCompiledRefinement.lean) refines compiled Core 21/21
> via per-opcode `CoreOpSpec` / opcode-indexed `CoreOpStep` (`isTrackedDex`-guarded non-stuttering vault steps,
> `SweepTrace`, residual-only `ClaimResolvedCoreStep` with `fromIns = 0`, `CoreOpTrace`, `s.vNav = 0` with zero
> `coreRebalance` and zero `lowerVNav`), plus companion traces under `CoreRely` on the five CPI companions — `#220`
> Stage 1; Stage 2 `CoreRely` removal remains open). See [`PROOFS.md` §8](PROOFS.md#8-known-proof-gaps).
>
> **No proof bodies need to be read.** The Lean 4 kernel (`leanprover/lean4:v4.36.0`) and
> [`TypedHygieneCheck`](Percolator/Verify/TypedHygieneCheck.lean) check every proof on `lake build`, reject `sorry` and reject axioms outside
> `[propext, Classical.choice, Quot.sound]`. What a human must read is the **statements**, including every
> hypothesis.

---

## 1. What a Human Auditor Actually Has to Read

Assuming trust in the Lean 4 kernel and the pinned `lean-svm` runtime model
(`b235c69b3359414ac408eecc217d630ed10cfce1`), the audit surface is the on-chain source plus the statements of
the theorems below.

| Step | Files | LOC | What to check |
|---|---|---:|---|
| **A. Core on-chain program** | [`Layout.lean`](Percolator/Layout.lean) (`468`), [`Core/Kernels.lean`](Percolator/Core/Kernels.lean) (`1,392`), [`Core/SimpleOps.lean`](Percolator/Core/SimpleOps.lean) (`122`), [`Core/VaultOps.lean`](Percolator/Core/VaultOps.lean) (`102`), [`Core/TradeAndLiqOps.lean`](Percolator/Core/TradeAndLiqOps.lean) (`106`), [`Core/Dispatch.lean`](Percolator/Core/Dispatch.lean) (`66`), [`Core/Impl/`](Percolator/Core/Impl/) (`2,273`) | `4,529` | The program itself. |
| **B. Core model and its promises** | [`PromiseCoreWorld`](Percolator/Verify/PromiseCoreWorld.lean), [`PromiseCoreConservation`](Percolator/Verify/PromiseCoreConservation.lean), [`PromiseCoreCustodyNi`](Percolator/Verify/PromiseCoreCustodyNi.lean), [`PromiseCoreFlatExit`](Percolator/Verify/PromiseCoreFlatExit.lean) | `863` | That [`CoreStep`](Percolator/Verify/PromiseCoreWorld.lean#L160) is a faithful abstraction of the handlers in A. **This is a human judgement: no refinement proof exists yet.** Then read the promise statements. |
| **C. Compiled Core promises** | [`PromiseCoreOutageWindDown`](Percolator/Verify/PromiseCoreOutageWindDown.lean), [`PromiseCoreLiqAndAdl`](Percolator/Verify/PromiseCoreLiqAndAdl.lean), [`PromiseCoreMultiDex`](Percolator/Verify/PromiseCoreMultiDex.lean), [`PromiseCoreCompiledBridge`](Percolator/Verify/PromiseCoreCompiledBridge.lean) | `1,048` | Statements about the real handlers, each marked compiled, arithmetic or model in its docstring. |
| **D. Handler and kernel specs** | `AbstractSimpleSpecs`, `AbstractVaultSpecs*`, `AbstractTradeAndLiqSpecs`, `AbstractKernelSpecs*` | `4,936` | Per-handler and per-kernel backward specs (§3, §4). |
| **E. Chain composition** | [`TypedChainComposition`](Percolator/Verify/TypedChainComposition.lean), `PromiseCoreWaveHandlers*` (`8` files), [`PromiseCoreMktInsLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean) | `859` + `6,309` + `421` | [`TypedWorld`](Percolator/Verify/TypedChainComposition.lean#L259) (the assumption record), [`WaveHandlers`](Percolator/Verify/TypedChainComposition.lean#L385) (the per-handler interface), its proof [`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420), the 21-opcode field frames (`#139`, `#178` / `#182`), [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218), [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L221), and the trace theorems. |
| **F. Certified ELF leaf** | [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean), [`CheckedDispatch`](https://github.com/aeyakovenko/lean-svm/blob/b235c69b3359414ac408eecc217d630ed10cfce1/LeanSVM/Verify/CheckedDispatch.lean) | `191` + `397` SDK | What a certified `percolator.so` would imply (§6). |
| **G. Runtime model** | pinned `lean-svm` | — | Trusted. |

The ten companion programs are outside the Core's trust base: Core holds no companion key. Their specs are
listed in [`PROOFS.md` §4.5](PROOFS.md#45-companion-programs).

---

## 2. `Layout.lean` Struct-by-Struct Map


All four on-chain account structures are zero-copy fixed-size byte buffers declared with `svm_struct` in [`Layout.lean`](Percolator/Layout.lean), validated at compile time by [`layout_sizes_valid`](Percolator/Layout.lean#L403) (`by decide`), and tied to the typed offsets by the `*_offsets_rfl` theorems.

> **Precision Note:** Each `Portfolio` (`976` B) consists of a `144`-byte header plus `8` (`MAX_LEGS`) ×
> `104`-byte `Leg` slots (`PflOff.legStride = 104`, `144 + 8 × 104 = 976`, `LegOff.lockedMm (96) + 8 = 104`).

### 2.1 `Dex` (`DexOff`, `136` B, magic `"PDEX"` `0x58454450`, version `2`)
* [`Layout.lean#L113-L128` (`Dex`)](Percolator/Layout.lean#L113-L128) (`svm_struct Dex`) · ABI parity: [`dex_offsets_rfl`](Percolator/Layout.lean#L340) (`rfl`)
* Invariants: the 5-bucket identity `C + I + R + F + B = V ≤ vaultTok.splAmount` is part of
  [`TypedChainGlobalInvAt`](Percolator/Verify/TypedChainComposition.lean#L220). Its preservation along compiled traces
  is [`typedChainTrace_vault_never_insolvent`](Percolator/Verify/TypedChainComposition.lean#L619), which takes
  `WaveHandlers` (proved, §4). Birth-frozen `quoteMint` / `vaultPda` are stated by
  [`AuthFrozen`](Percolator/Verify/TypedChainComposition.lean#L226).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"PDEX"` (`0x58454450`) |
| `4` | `1` | `version` | `2` |
| `5` | `1` | `vaultBump` | PDA bump for `vaultPda` (`TAG_DEX_VAULT = "dvlt"`) |
| `6` | `1` | `decimals` | SPL quote mint decimals |
| `7` | `1` | `allowFreeze` | `0` forbid freeze authority; `1` allow |
| `8` | `32` | `quoteMint` | Birth-frozen quote SPL mint |
| `40` | `32` | `vaultPda` | Birth-frozen vault token account owner PDA |
| `72` | `8` | `nextMarketId` | Monotonic market ID counter |
| `80` | `8` | `nextPortfolioId` | Monotonic portfolio ID counter |
| `88` | `8` | `vaultBalance` | `V` — tracked vault balance |
| `96` | `8` | `totalCapital` | `C_tot` — sum of portfolio `capital + totalLockedMm` |
| `104` | `8` | `totalInsurance` | `I_tot` — sum of market `insurance` |
| `112` | `8` | `totalResidual` | `R_tot` — sum of market `realizedPool` |
| `120` | `8` | `totalRewards` | `F_tot` — sum of market `rewardAccrued` |
| `128` | `8` | `totalBuffer` | `B_tot` — sum of market `buffer` (`C+I+R+F+B = V`) |

### 2.2 `Market` (`MktOff`, `464` B, magic `"MKTP"` `0x50544B4D`)
* [`Layout.lean#L132-L176` (`Market`)](Percolator/Layout.lean#L132-L176) (`svm_struct Market`) · ABI parity: [`market_offsets_rfl`](Percolator/Layout.lean#L352) (`rfl`)
* Invariants: [`MktGlobalInv`](Percolator/Verify/TypedChainComposition.lean#L185) (ADL indices `≤ ADL_ONE`,
  `maxFrontBps ≤ 10_000`, PotMutex `realizedPool = 0 ∨ insFronted = 0`, `maxFrontBps = 0 → insFronted = 0`, and
  `resolvedNum ≤ resolvedDen` once `status = RESOLVED`; it states nothing about the `cumFronted` / `cumRepaid`
  counters); birth-frozen rule fields via [`mktFrozenFields`](Percolator/Verify/TypedChainComposition.lean#L207) /
  [`AuthFrozen`](Percolator/Verify/TypedChainComposition.lean#L226). Both are preserved on compiled traces through
  `WaveHandlers` (proved, §4). The SDK deletes drained writable accounts at commit. See [`reaped_trace_safety`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L109).
  Funding and native reserve assumptions imply DEX and vault survival. A retired or deleted market key can be reused.
  Per-kernel effects are in the `AbstractKernelSpecs*` files (§3).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"MKTP"` (`0x50544B4D`) |
| `4` | `1` | `status` | `0=ACTIVE`, `1=WINDDOWN`, `2=RESOLVED`, `3=TOMBSTONED` *(byte 5 reserved 0)* |
| `6` | `2` | `maxFrontBps` | Birth-frozen cap (`0..10000`) on `I_m` fronting |
| `8` | `8` | `marketId` | Unique market ID (`< nextMarketId`) |
| `16` | `32` | `dex` | Owning `Dex` pubkey |
| `48` | `32` | `oracleAuth` | Authorized oracle signer/program |
| `80` | `8` | `markPrice` | Latest mark price (`E6`) |
| `88` | `8` | `lastOracleSlot` | Last oracle update slot |
| `96` | `8` | `windDownSlot` | Legacy reserved zero (`Layout.lean` field retained in ABI; unused by `Core`) |
| `104` | `8` | `exitWindow` | Legacy reserved zero (`Layout.lean` field retained in ABI; unused by `Core`, wind-down `ClearDeadLeg` has no wait) |
| `112` | `8` | `maxStaleness` | Max oracle age (`≤ 9_000` slots) *(bytes 120..127 reserved 0)* |
| `128` | `8` | `imBps` | Initial margin (bps) |
| `136` | `8` | `mmBps` | Maintenance margin (bps) |
| `144` | `8` | `liqFeeBps` | Liquidation fee cap (bps) |
| `152` | `8` | `tradeFeeBps` | Trade fee (bps, 100% routed to `rewardAccrued`) |
| `160` | `8` | `maxMoveBps` | Per-oracle-update price clamp (bps) |
| `168` | `8` | `maxOi` | Open interest cap (`≤ MAX_OI`) |
| `176` | `8` | `realizedPool` | `R_m` — isolated market loser backing |
| `184` | `8` | `insurance` | `I_m` — isolated market insurance |
| `192` | `8` | `totalPosPnl` | `P^+_m` — total unclaimed positive PnL |
| `200` | `8` | `totalInsShares` | Reserved zero (LP shares live in `InsuranceModule`) |
| `208` | `8` | `oiLong` | Effective long OI |
| `216` | `8` | `oiShort` | Effective short OI |
| `224` | `8` | `rawBasisLong` | Raw long basis sum across legs |
| `232` | `8` | `rawBasisShort` | Raw short basis sum across legs |
| `240` | `8` | `adlLong` | Derived long ADL factor (scale `10^9`) |
| `248` | `8` | `adlShort` | Derived short ADL factor (scale `10^9`) |
| `256` | `8` | `kLong` | Cumulative long PnL/funding index (biased `K_ZERO = 2^62`) |
| `264` | `8` | `kShort` | Cumulative short PnL/funding index (biased `K_ZERO = 2^62`) |
| `272` | `8` | `resolvedNum` | Terminal pro-rata payout numerator |
| `280` | `8` | `resolvedDen` | Terminal pro-rata payout denominator |
| `288` | `8` | `activeLegs` | Count of active open legs on this market |
| `296` | `8` | `minMm` | Mandatory nonzero MM floor |
| `304` | `8` | `rewardAccrued` | `F_m` — accrued trade fees (`rewardRecipient`-only) |
| `312` | `32` | `rewardRecipient` | Birth-frozen reward authority |
| `344` | `8` | `fundingCfg` | Packed immutable funding config (`baseInt\|deadband\|max8h\|decay`) |
| `352` | `8` | `premiumEwma` | Perp-vs-spot premium EWMA (biased `PREM_ZERO = 2^62`) |
| `360` | `8` | `insFronted` | Active USDC fronted from `I_m` (repaid senior to `R_m`) |
| `368` | `32` | `insuranceAuth` | Birth-frozen `I_m` withdraw authority (`0` = donate-only) |
| `400` | `8` | `buffer` | `B_m` — isolated bad-debt buffer cash |
| `408` | `32` | `bufferAuth` | Birth-frozen buffer withdraw authority (`0` = donate-only) |
| `440` | `8` | `cumFronted` | Monotonic counter of USDC fronted from `I_m` |
| `448` | `8` | `cumRepaid` | Monotonic counter of USDC repaid to `insFronted` |
| `456` | `8` | `cumBadDebtPaid` | Monotonic counter of bad debt paid from `buffer` |

### 2.3 `Portfolio` Header (`PflOff`, `144` B header + `8 × 104` B legs = `976` B, `"PFLO"` `0x4F4C4650`)
* [`Layout.lean#L179-L189` (`PortfolioHeader`)](Percolator/Layout.lean#L179-L189) (`svm_struct PortfolioHeader`), [`portfolioLayout`](Percolator/Layout.lean#L209) · ABI parity: [`portfolio_offsets_rfl`](Percolator/Layout.lean#L380) (`rfl`), [`portfolioLayout_totalSize`](Percolator/Layout.lean#L399)
* Invariants: [`PflMmExact`](Percolator/Verify/TypedChainComposition.lean#L177) (`totalLockedMm` equals the per-leg sum)
  and the compiled kernel fact [`syncLegMargins_sums`](Percolator/Verify/AbstractKernelSpecs.lean#L630) (a margin
  sync keeps `totalMm`, `totalIm` and `totalLockedMm` equal to their per-leg sums).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `4` | `magic` | `"PFLO"` (`0x4F4C4650`) |
| `4` | `1` | `legCount` | Active leg count (`0..8`) *(bytes 5..7 reserved 0)* |
| `8` | `8` | `portfolioId` | Monotonic portfolio ID |
| `16` | `8` | `totalLockedMm` | Sum of active legs' isolated `lockedMm` |
| `24` | `32` | `dex` | Owning `Dex` pubkey |
| `56` | `32` | `owner` | Owner pubkey |
| `88` | `8` | `capital` | Free shared cross-margin collateral |
| `96` | `8` | `totalMm` | Sum of active legs' `cachedMm` |
| `104` | `8` | `totalIm` | Sum of active legs' `cachedIm` |
| `112` | `32` | `matcherCtx` | Optional CPI-out matcher context (`0` = disabled) |

### 2.4 `Leg` (`LegOff`, `104` B = `PflOff.legStride`, 8 slots at `144 + i * 104`)
* [`Layout.lean#L192-L205` (`Leg`)](Percolator/Layout.lean#L192-L205) (`svm_struct Leg`) · sizes: [`layout_sizes_valid`](Percolator/Layout.lean#L403) (`by decide`)
* Invariants: leg-slot frames [`legSlotFrame`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L793) and
  [`Ctx.other_leg`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L249) (a write to one leg slot leaves the other slots
  unchanged), and slot release [`freeLegIfEmpty_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L829).

| Offset | Size | Field | Description |
|---:|---:|---|---|
| `0` | `1` | `active` | `0=empty`, `1=active` |
| `1` | `1` | `side` | `0=flat`, `1=long`, `2=short` |
| `2` | `1` | `bankruptMark` | `1` iff stamped by permissionless bankrupt probe |
| `3` | `1` | `postOracle` | `1` iff `syncLegMargins` ran at `mkt.lastOracleSlot == curSlot` *(bytes 4..7 reserved 0)* |
| `8` | `8` | `marketId` | Market ID |
| `16` | `32` | `market` | Market pubkey |
| `48` | `8` | `rawBasis` | Pre-ADL raw basis quantity |
| `56` | `8` | `entryK` | Last settled cumulative `k` |
| `64` | `8` | `posPnl` | Unclaimed positive PnL claimable on `R_m` |
| `72` | `8` | `cachedMm` | Latest MM requirement for this leg |
| `80` | `8` | `cachedIm` | Latest IM requirement for this leg |
| `88` | `8` | `lastRefreshSlot` | Same-slot refresh witness |
| `96` | `8` | `lockedMm` | Isolated per-leg MM firewall |


---

---

## 3. Typed Core Internal Kernel Table

Kernel specs are **compiled**: they execute the Lean kernel symbolically on `SvmState`. Most are backward
(`kernel … = .ok r s' → …`). They live in the namespace `Percolator.Core.Kernels.Specs` (`529` audited
theorems).

| Core kernel | Source | Spec |
|---|---|---|
| `settleAndRefreshLeg` | [`settleAndRefreshLeg`](Percolator/Core/Kernels.lean#L964) | [`settleAndRefreshLeg_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L1099), [`settleAndRefreshLeg_core`](Percolator/Verify/AbstractKernelSpecs.lean#L1035) |
| `settleFirewallLoss` | [`settleFirewallLoss`](Percolator/Core/Kernels.lean#L931) | [`settleFirewallLoss_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L831), [`compiled_firewall_exhausts_equity_first`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L180) |
| `realizeWinnerPnl`, `realizeFrontedPnl` | [`realizeWinnerPnl`](Percolator/Core/Kernels.lean#L825) | [`realizeWinnerPnl_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L389), [`realizeFrontedPnl_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L254) |
| `writeOffShortfall` | [`writeOffShortfall`](Percolator/Core/Kernels.lean#L868) | [`writeOffShortfall_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L417), [`compiled_buffer_absorbs_shortfall`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L194) |
| `creditMarketFromLoser` | [`creditMarketFromLoser`](Percolator/Core/Kernels.lean#L782) | [`creditMarketFromLoser_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L318) |
| `syncLegMargins` | [`syncLegMargins`](Percolator/Core/Kernels.lean#L730) | [`syncLegMargins_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L528), [`syncLegMargins_sums`](Percolator/Verify/AbstractKernelSpecs.lean#L630) |
| `computeMarginReq`, `computeMarginWithAdlFloor` | [`computeMarginReq`](Percolator/Core/Kernels.lean#L251) | [`computeMarginReq_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L620), [`computeMarginWithAdlFloor_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L631) |
| `mulDiv64Sat`, `mulDiv64CeilSat`, `creditSatGain` | [`mulDiv64CeilSat`](Percolator/Core/Kernels.lean#L211) | [`mulDiv64Sat_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L571), [`mulDiv64CeilSat_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L589), [`creditSatGain_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L844) |
| `deriveAdlU64`, `proportionalRawRedU64`, `postAdlRawAddU64`, `proportionalOiForRawU64` | [`deriveAdlU64`](Percolator/Core/Kernels.lean#L661) | [`deriveAdlU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L635), [`proportionalRawRedU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L666), [`postAdlRawAddU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L677), [`proportionalOiForRawU64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L672) |
| `effQtyCeil`, `legCloseCap` | [`effQtyCeil`](Percolator/Core/Kernels.lean#L223) | [`effQtyCeil_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L722), [`legCloseCap_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L727) |
| `sideCapAndRedU64` | [`sideCapAndRedU64`](Percolator/Core/Kernels.lean#L1059) | [`sideCapAndRedU64_spec`](Percolator/Verify/AbstractCensorshipBounds.lean#L235), [`compiled_close_strictly_reduces_position`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L298) |
| `findLegLoop`, `findEmptySlotLoop`, `freeLegIfEmpty` | [`findLegLoop`](Percolator/Core/Kernels.lean#L148) | [`findLegLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L766), [`findEmptySlotLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L776), [`freeLegIfEmpty_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L829) |
| `verifyLegFreshAgainstMkt`, `verifyLegMktFresh`, `checkAllLegsFreshLoop`, `requirePortfolioIm` | [`verifyLegFreshAgainstMkt`](Percolator/Core/Kernels.lean#L270) | [`verifyLegFreshAgainstMkt_spec`](Percolator/Verify/AbstractKernelSpecs.lean#L20), [`verifyLegMktFresh_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L83), [`checkAllLegsFreshLoop_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L865), [`requirePortfolioIm_header`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L145) |
| `mulHi64`, `satAddGain`, `adlDustMargin`, `activeEffQty` | [`mulHi64`](Percolator/Core/Kernels.lean#L196) | [`mulHi64_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L526), [`satAddGain_toNat`](Percolator/Verify/AbstractKernelSpecs.lean#L841), [`adlDustMargin_toNat`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L628), [`activeEffQty_spec`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L731) |
| `legPtrAt`, `zeroWordsLoop`, `findMktInArrLoop`, `findMktInTrailLoop` | [`legPtrAt`](Percolator/Core/Kernels.lean#L142) | [`legPtrAt_eq`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L232), [`zeroWordsLoop_eq`](Percolator/Verify/AbstractKernelSpecsCtx.lean#L785), [`findMktInArrLoop_pure`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L48), [`findMktInTrailLoop_readback`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L57) |
| `requireTradeIm`, `fundedLegPnl`, `sumFundedPnlLoop` (`#342`) | [`requireTradeIm`](Percolator/Core/Kernels.lean#L615) | [`requireTradeIm_header`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L308), [`fundedLegPnl_le`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L176), [`fundedLegPnl_le_pool`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L205), [`creditedLegPnl_stale`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L234) |
| `tradeCore` | [`tradeCore`](Percolator/Core/Kernels.lean#L1137) | [`tradeCore_openImChecks`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L339) (opening trade-margin checks only) |
| `oracleCompute` (side pay) | [`oracleCompute`](Percolator/Core/Impl/AdminOpsDsl.lean#L36) | [`applySidePay_usd_roundtrip_bleed_bound`](Percolator/Verify/TypedAdlSafety.lean#L83) (arithmetic) |
| `validateMatcherHeaderDsl`, `validateMatcherLegDsl` | [`validateMatcherHeaderDsl`](Percolator/Core/Impl/TradeMatcherDsl.lean#L76) | [`matcherHeader_valid`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L31), [`matcherLeg_valid`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L37) |
| `settleOffersLoopDsl`, matcher CPI | [`settleOffersLoopDsl`](Percolator/Core/Impl/TradeMatcherDsl.lean#L190) | [`settleOffersLoopDsl_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1198), [`invokeMatcher_bundle_frame`](Percolator/Verify/PromiseCoreWaveHandlersTradeMatcher.lean#L690) |

**Kernels with no dedicated spec theorem in this stack:** `bilateralReduceCore`,
`closeSingleLegSide`, `applyExecSpread`, `creditTradeFee`, `creditLegRaw`, `debitLegRaw`, `findOrAllocLegSlot`,
`legCloseCapU64`, `blendPremium`, `fillPremium`, `updatePremiumEwma`,
`loadOptU8`, `loadOptU64`. The small guard and read helpers `pubkeyIsZero`, `checkTokenProg`,
`getClockSlot`, `checkOracleFresh` and `sideEffQty` have no
dedicated theorem either; they are unfolded inside the handler specs that run through them. `tradeCore` has
only the opening-margin statement above and the hand-off IM check
[`tradeCore_handOffImCheck`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L992). `tradeNettedCore` has only the
flip rule [`tradeNettedCore_flip_bothIm`](Percolator/Verify/PromiseCoreBackwardSafety.lean#L93): under an assumed
portfolio layout, an opened residual passes opening-trade margin (IM counting pending gains, `#342`) on both portfolios and a hand-off that uses up the rest passes it on its
receiver. `sweepResolvedDust` has only the frame
[`sweepResolvedDust_preserves_pfl`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L423) (it keeps the portfolio
header and all 8 legs, which is how [`handleClaimResolved_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L843)
reads the claimed leg's `posPnl = 0` and `resolvedPayout = 0` at `post`, `#202`). The legacy
stack carried invariant-preservation frames for most of these; they were removed. An auditor must read these
kernels in source.

---

## 4. All 21 Live Opcodes + Dead Opcodes 1-to-1 Audit Matrix

[`dispatch`](Percolator/Core/Dispatch.lean#L14) routes byte `ix[0]` to the 21 live handlers and rejects dead opcodes
(`1, 3, 15, 18, 20, ≥26`) with `PErr.invalidInstruction` (`123`). [`entrypoint`](Percolator/Core/Dispatch.lean#L63) wraps it with
`SolanaM.runEntry`.

- **Dispatcher structure (proved):** [`dispatch_cases`](Percolator/Verify/TypedChainComposition.lean#L137) splits a
  successful run into the 21 opcode/handler pairs.
  [`dispatch_eq_route`](Percolator/Verify/TypedChainComposition.lean#L84),
  [`dispatch_invalid_opcodes_err`](Percolator/Verify/TypedChainComposition.lean#L91) and
  [`dispatch_empty_ix_err`](Percolator/Verify/TypedChainComposition.lean#L109) cover routing, dead opcodes and empty
  instruction data.
- **Per-handler invariant preservation (`HandlerPres w op`): proved for all 21 opcodes** (`#200` G1).
  [`WaveHandlers`](Percolator/Verify/TypedChainComposition.lean#L385) bundles the 21 obligations and
  [`core_wave_handlers`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1420) constructs it for every `TypedWorld`,
  by projecting [`core_handler_kept`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1416).
  The proof uses [`vaultOpsKept`](Percolator/Verify/PromiseCoreWaveHandlersVault.lean#L403)
  for the seven token operations and [`nonVault_handlerBoth`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1403)
  for all fourteen other operations. Each is a backward
  statement: from `w.Inv c`, a successful run commits to a chain with `w.Inv`, `w.Frozen` and the vault ledger
  inequalities, under `AgaveTxBounds`, `CpiPolicyAgave`, `Token2022NoOwnerEscalation`, the signer policy and
  `VaultSeedScope` ([`PROOFS.md` §6.7](PROOFS.md#67-wavehandlers-all-21-handler-obligations-eight-files-200-g1)).
- **Insurance-step and buffer-step laws `MktInsStepLaw`, `MktBufStepLaw`: proved for all 21 opcodes** (`#206` row E / G5, `#220`).
  [`core_op_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L212),
  [`core_dispatch_mktInsStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L218),
  [`core_op_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L215) and
  [`core_dispatch_mktBufStepLaw`](Percolator/Verify/PromiseCoreMktInsLaw.lean#L221) derive `MktInsStepLaw w.progId
  signers` and full `MktBufStepLaw w.progId signers` (`BufStatusMono`, `BufResolvedSweep` with
  `bufPreSweep`/`BufResolvedRouting`, insurance/fronted/bad-debt frame on signed buffer withdrawal, and exact
  `cumBadDebtPaid` delta on non-resolution buffer drops) across all 21 live Core opcodes (ops 0, 2, 4, 5, 10–14, 17,
  19, 22, 23 via `HandlerRel` `InsRel` / `BufRel`, 16 via `ResolveRel` / `BufRel`, and the seven vault ops via
  `PostGen`), under the same per-step premises with `TxVaultScope`.
- **Whole-dispatch invariants:**
  [`typedChainTrace_preserves_globalInv`](Percolator/Verify/TypedChainComposition.lean#L609),
  [`typedChainTrace_vault_never_insolvent`](Percolator/Verify/TypedChainComposition.lean#L619) and
  [`typedChainTrace_no_unauthorized_outflow`](Percolator/Verify/TypedChainComposition.lean#L624) take `WaveHandlers` and
  hold on compiled traces once it is passed
  ([`core_compiled_trace_preserves_globalInv`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1517) and
  [`core_compiled_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1536) are the first
  and third without the argument); Agave traces also need
  [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L563) on outflow opcodes `7, 9, 12, 21, 25`, and on
  every matcher step `Token2022NoOwnerEscalation` for the matcher's CPI handler (the `matcherTx` case of
  [`VaultScopedStep`](Percolator/Verify/TypedChainComposition.lean#L538)).
- **One concrete successful run (Witness):** [`test92_handleInitDex_committed_exists`](Percolator/Verify/TypedToken2022InitFixture.lean#L103)
  and [`test92_handleInitDex_exists`](Percolator/Verify/TypedToken2022InitFixture.lean#L121) show that `handleInitDex` returns `.ok` and commits the
  vault fields on one fixed safe KYC Token-2022 mint fixture, with [`test92_bounds`](Percolator/Verify/TypedToken2022InitFixture.lean#L108) giving its
  transaction bounds, while [`permanentDelegate_handleInitDex_rejected`](Percolator/Verify/TypedToken2022InitFixture.lean#L133) proves rejection of a `PermanentDelegate` mint even under `allowFreeze = 1`. It is a single closed instance, not a general success theorem.
- **Not proved:** market PnL solvency after every opcode, finite account sums across opcodes, and general
  handler-success theorems for the 21 live handlers. Eight handlers have a single-transaction forward theorem on
  compiled `dispatch`, each under the stated restriction: `StartWindDown`
  ([`op14_startWindDown_constructive`](Percolator/Verify/RefineWindDown.lean#L111)), `ResolveMarket` only with
  `totalPosPnl ≠ 0` ([`op16_resolveMarket_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L416)),
  `CloseAccount` ([`op19_closeAccount_constructive`](Percolator/Verify/PromiseCoreWindDownFwd.lean#L54)), `RefreshLeg`
  only in its one-byte form ([`op10_refreshLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L541)),
  `ClearDeadLeg` only on a side with zero open interest
  ([`op13_clearDeadLeg_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L471)), `ClaimResolved` only with
  `posPnl < totalPosPnl` ([`op17_claimResolved_constructive`](Percolator/Verify/PromiseCoreCranksFwd.lean#L608)),
  `WithdrawCollateral` only from a portfolio with no active leg on classic SPL Token
  ([`op7_flat_withdraw_exists`](Percolator/Verify/PromiseCoreFlatWithdrawFwd.lean#L607)), and `Trade` only for the
  mode-1 reduce of both settled legs on unreduced sides, partial or full, with the off-mark spread payer closing in full
  ([`core_dispatch_bilateral_reduce_close_exists`](Percolator/Verify/PromiseCoreTradeFwd.lean#L403)).
- **Write frames over `Core.dispatch` (Compiled, 21 of 21 opcodes; `#139`, `#178` / `#182`):** derived directly from
  `WaveHandlers` (`core_handler_kept`), a successful serialized `Core.dispatch` leaves every existing `Market`
  still a `Market` (`IsMktAcct`) — retirement is ruled out on all 20 opcodes other than 19 (`CloseAccount`) —
  keeping `markPrice`, `lastOracleSlot`, `kLong` and
  `kShort` unless the opcode is 4, including `Liquidate` in both modes
  ([`core_dispatch_oracle_field_frame_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1482)), keeping
  `cumBadDebtPaid` unless it is 13 or a mode-0 `Liquidate` with `ix[1] ≠ 1`
  ([`core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1495)),
  and keeping `buffer` unless it is 13, 16, 17, 24, 25 or a mode-0 `Liquidate` with `ix[1] ≠ 1`
  ([`core_dispatch_nonbankrupt_preserves_buffer_21`](Percolator/Verify/PromiseCoreWaveHandlersLiq.lean#L1507));
  mode-1 `Liquidate` takeover is covered in all three. Assumed: `AgaveTxBounds`, `w.Inv c`, `CpiPolicyAgave`,
  `Token2022NoOwnerEscalation`, `ExtendedSignerOk` and `w.TxVaultScope`.

| Op | Handler | Source | Backward spec | User-level summary |
|---:|---|---|---|---|
| **0** | `handleInitDex` | [`handleInitDex`](Percolator/Core/SimpleOps.lean#L20) | [`handleInitDex_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2979) | [`initDex_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L205); concrete successful fixture [`test92_handleInitDex_committed_exists`](Percolator/Verify/TypedToken2022InitFixture.lean#L103) |
| **2** | `handleCreateMarket` | [`handleCreateMarket`](Percolator/Core/SimpleOps.lean#L48) | [`handleCreateMarket_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L3078) | — |
| **4** | `handleUpdateOracle` | [`handleUpdateOracle`](Percolator/Core/SimpleOps.lean#L74) | [`handleUpdateOracle_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2459) | [`updateOracle_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L213), [`core_op4_oracle_auth_and_clamp`](Percolator/Verify/TypedOracleAdapterSpecs.lean#L223) |
| **5** | `handleInitPortfolio` | [`handleInitPortfolio`](Percolator/Core/SimpleOps.lean#L83) | [`handleInitPortfolio_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L809) | — |
| **6** | `handleDepositCollateral` | [`handleDepositCollateral`](Percolator/Core/VaultOps.lean#L51) | [`handleDepositCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1524) | [`depositCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L239) |
| **7** | `handleWithdrawCollateral` | [`handleWithdrawCollateral`](Percolator/Core/VaultOps.lean#L54) | [`handleWithdrawCollateral_spec`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1823) | [`withdrawCollateral_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L249), [`compiled_withdraw_guards_match_model`](Percolator/Verify/PromiseCoreFlatExit.lean#L144) |
| **8** | `handleDepositInsurance` | [`handleDepositInsurance`](Percolator/Core/VaultOps.lean#L69) | [`handleDepositInsurance_gen_noWrap`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1394) | — |
| **9** | `handleWithdrawInsurance` | [`handleWithdrawInsurance`](Percolator/Core/VaultOps.lean#L77) | [`handleWithdrawInsurance_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1398) | — |
| **10** | `handleRefreshLegDsl` | [`handleRefreshLegDsl`](Percolator/Core/Impl/TradeDsl.lean#L155) | [`handleRefreshLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L906) (through [`handleRefreshLegDsl_iff_old`](Percolator/Verify/TypedRefreshDslBridge.lean#L1646)) | — |
| **11** | `handleTradeDsl` | [`handleTradeDsl`](Percolator/Core/Impl/TradeDsl.lean#L233) | [`handleTrade_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L371) (through [`handleTradeDsl_iff_old`](Percolator/Verify/TypedTradeDslBridge.lean#L323)) | [`trade_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L224) |
| **12** | `handleLiquidate` | [`handleLiquidate`](Percolator/Core/TradeAndLiqOps.lean#L41) | [`handleLiquidate_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L732) | [`liquidate_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L272), [`healthy_position_immune_to_liquidation`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L109) |
| **13** | `handleClearDeadLeg` | [`handleClearDeadLeg`](Percolator/Core/TradeAndLiqOps.lean#L44) | [`handleClearDeadLeg_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L960) | — |
| **14** | `handleStartWindDown` | [`handleStartWindDown`](Percolator/Core/SimpleOps.lean#L92) | [`handleStartWindDown_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L429) | [`compiled_startWindDown_needs_stale_oracle`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L247) |
| **16** | `handleResolveMarket` | [`handleResolveMarket`](Percolator/Core/SimpleOps.lean#L96) | [`handleResolveMarket_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2002) | — |
| **17** | `handleClaimResolved` | [`handleClaimResolved`](Percolator/Core/TradeAndLiqOps.lean#L91) | [`handleClaimResolved_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L843) | [`payout_matches_compiled_claim`](Percolator/Verify/PromiseCoreOutageWindDown.lean#L239) |
| **19** | `handleCloseAccount` | [`handleCloseAccount`](Percolator/Core/SimpleOps.lean#L108) | [`handleCloseAccount_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L2750) | — |
| **21** | `handleClaimReward` | [`handleClaimReward`](Percolator/Core/VaultOps.lean#L100) | [`handleClaimReward_complete`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1417) | — |
| **22** | `handleSetPortfolioMatcher` | [`handleSetPortfolioMatcher`](Percolator/Core/SimpleOps.lean#L117) | [`handleSetPortfolioMatcher_spec`](Percolator/Verify/AbstractSimpleSpecs.lean#L1080) | — |
| **23** | `tradeWithMatcherEntry` | [`tradeWithMatcherEntry`](Percolator/Core/Impl/TradeMatcherDsl.lean#L297) | [`tradeWithMatcherEntry_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1242) (guards), [`settleOffersLoopDsl_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1198) (settlement loop), [`tradeWithMatcherAuthSolvencyAndFrame_proved`](Percolator/Core/Proofs/TradeMatcher.lean#L1201) (whole handler) | [`dispatch_tradeWithMatcher_auth_spec`](Percolator/Verify/AbstractTradeAndLiqSpecs.lean#L1448) |
| **24** | `handleDepositBuffer` | [`handleDepositBuffer`](Percolator/Core/VaultOps.lean#L84) | [`handleDepositBuffer_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1405) | — |
| **25** | `handleWithdrawBuffer` | [`handleWithdrawBuffer`](Percolator/Core/VaultOps.lean#L93) | [`handleWithdrawBuffer_gen`](Percolator/Verify/AbstractVaultSpecsCollateral.lean#L1414) | — |
| **Dead** (`1,3,15,18,20,≥26`) | `SolanaM.fail PErr.invalidInstruction` | [`dispatch`](Percolator/Core/Dispatch.lean#L14) | [`dispatch_invalid_opcodes_err`](Percolator/Verify/TypedChainComposition.lean#L91) | [`certified_core_unknown_opcode_rejects`](Percolator/Verify/TypedCertifiedCore.lean#L171) (conditional on the artifact) |

Rows 10 and 11 name the deployed handlers. Their backward specs are stated on the old imperative text in
[`LegacyTrade`](Percolator/Core/Proofs/LegacyTrade.lean), which is not deployed; the linked `*_iff_old` theorems carry them
to the deployed handlers on serialized transactions within the stated bounds.

**How to read two of the summaries.**

- [`trade_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L224) is the direct trade, **opcode 11**. It
  establishes signatures from the accounts supplied in the two authority slots and two distinct portfolio keys. It does
  not establish that those signers equal the owners stored in the portfolios.
- [`liquidate_summary`](Percolator/Verify/PromiseCoreCompiledBridge.lean#L272) chains
  `unpack → getClockSlot → findLegLoop → settleAndRefreshLeg → liqFreshState` and the liquidatable guard
  (portfolio under-margin or, in Mode 1, the near-bankrupt target leg of `#366`)
  directly from the successful run, via the one shared execution `handleLiquidate_spec`; the loop context's
  trailing cursor and count are bound to the handler's own `liqTrail` block. The fee cap, the fee transfer and
  `post` are not in it; the fee cap is only
  in `handleLiquidate_spec`, which pins neither `maxFee` nor the transfer states.
  [`healthy_position_immune_to_liquidation`](Percolator/Verify/PromiseCoreLiqAndAdl.lean#L109) binds the exact leg index `findLegLoop`
  selects and the exact `mode == 0` flag read from the instruction.

**Mapping to the Core model.** The 21 broad actions of [`CoreAction`](Percolator/Verify/PromiseCoreWorld.lean#L132) are one per opcode
family plus `externalNoise`. They are not in one-to-one correspondence with the 21 opcodes: for example
`trade` covers Ops 11 and 23, and one compiled transaction may correspond to several model steps. The model
omits prices, funding and PnL formulas and keeps pools global. Checking that each `CoreStep` constructor is a
sound abstraction of its handlers is manual review until the refinement is proved
([`PROOFS.md` gap G2](PROOFS.md#8-known-proof-gaps)).

**Tests.** Runtime coverage is in [`svm-runner/src/main.rs`](svm-runner/src/main.rs) and
[`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs) (106 `#[test]` functions, counted from
source, not re-run for this document). Tests are execution evidence, not theorems.

---

## 5. Independent Verification Checklist

1. **Check all Lean proofs and the hygiene audit** (axioms limited to
   `[propext, Classical.choice, Quot.sound]`, no `sorry`):
   ```bash
   lake build --wfail Percolator Percolator.Verify.TypedHygieneCheck
   ```

2. **Check module reachability, the certified index and the documentation** (source-text checks only):
   ```bash
   python3 -B scripts/check_orphans.py
   python3 -B scripts/check_certified_artifacts.py
   python3 -B scripts/check_docs.py
   ```

3. **Compile and `--certify` the typed core** (entry module `Percolator.Core.Dispatch`, entrypoint
   `Percolator.Core.entrypoint`; the ten companions and two fixtures are built the same way in
   [`scripts/build-and-test.sh`](scripts/build-and-test.sh)):
   ```bash
   lake build lean-svm:lean-svm && \
     LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" \
     .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Core.Dispatch \
       Percolator.Core.entrypoint -o build/percolator.so --certify
   ```
   This builds `percolator.so` only. Do not follow it with
   `scripts/check_certified_artifacts.py --check-build-dir build`: that option checks **all 12** indexed ELFs
   (not just Core) and reports every absent one as an error, so it fails after a Core-only build. Run it after
   step 4, which builds all of them. To check Core alone, compare `wc -c` and `sha256sum` of
   `build/percolator.so` with the Core entry of the index by hand.
   Expected sizes and SHA-256 digests for the 12 targets are pinned in [`TypedCertifiedIndex`](Percolator/Verify/TypedCertifiedIndex.lean).

4. **Run the full pipeline** (proofs, 13 `--certify` ELFs, LiteSVM suites, `cargo test --release`):
   ```bash
   ./scripts/build-and-test.sh
   # All 12 indexed ELFs now exist: compare each with its pinned size and digest.
   python3 -B scripts/check_certified_artifacts.py --check-build-dir build
   ```

5. **Read the hypotheses.** For every theorem you rely on, check whether it takes `RefinesStep`, `CoreRely`,
   `CheckedArtifact`, a replay certificate with its source, input and runtime obligations, a CPI contract or
   an exit-game rely. Those are not discharged. An argument `H : WaveHandlers w` is supplied by
   `core_wave_handlers w`.

---

## 6. Certification & TCB Boundary

Full detail for all 12 targets: [`PROOFS.md` §5.1](PROOFS.md#51-certification--tcb-boundary). The 12 targets
are `Core`, `PercolatorVault`, `InsuranceModule`, `RewardModule`, `GovernanceModule`, `IncentivesModule`,
`OracleAdapter`, `OracleAmmMatcher`, `EwmaOracle`, `Matcher`, `LimitMatcher` and the test fixture `EvilMatcher`.

**Vocabulary (all defined in the pinned compiler, not here).**

- `ProgramMachine`: the sBPF machine semantics an ELF runs on in the model.
- `StrictElfArtifact`: the older artifact record, indexed by a Lean environment and entrypoint and carrying
  the compile equation. The current Core leaf takes no such parameter; the name survives only in a docstring.
- `CheckedArtifact sz hex`: the environment-independent replacement: validator acceptance plus ELF byte size
  `sz` and SHA-256 digest `hex`. It does not itself say which Lean program the ELF came from. The Core leaf
  already took a `CheckedArtifact` in the parent of the reduction commit (`3cd058ee`, from `#169`); the
  reduction did not introduce it.
- `FullCursorReplayCertificate`: a replayable certificate for the cursor-scratch ABI that yields a
  `CheckedArtifact`. It does not discharge the rest: the replay theorem still takes separate source, input
  and runtime obligations as hypotheses (`SourceCorrespondenceOn`, the per-input runtime preconditions
  `CursorRuntimeInput` and the per-input source-level obligations `CursorSourceObligations`). (`FullReplayCertificate` is the direct-ABI variant used by `EvilMatcher`, with its own input
  and runtime premises.)

**The Core leaf** [`TypedCertifiedCore`](Percolator/Verify/TypedCertifiedCore.lean) pins `percolator.so` at `136,128` bytes and proves, for any
`art : CheckedArtifact expectedElfSize expectedSha256Hex` and per-input `CheckedCursorRuntimeObligations`:

| Theorem | Says |
|---|---|
| [`certified_core_refines_dispatch_ok`](Percolator/Verify/TypedCertifiedCore.lean#L154) | A successful `Core.dispatch` run is matched by a non-trapping, deterministic halting `ProgramMachine` run of the artifact with code `0`, agreeing with the Lean post-state on account memory and host metadata (stack pointer ignored) |
| [`certified_core_refines_dispatch_err`](Percolator/Verify/TypedCertifiedCore.lean#L163) | The same for an error return |
| [`certified_core_unknown_opcode_rejects`](Percolator/Verify/TypedCertifiedCore.lean#L171), [`certified_core_empty_ix_rejects`](Percolator/Verify/TypedCertifiedCore.lean#L182) | Dead opcodes and empty instruction data are rejected by the artifact |
| [`certified_core_chain_txn_commit`](Percolator/Verify/TypedCertifiedCore.lean#L192) | The committed `Chain` state equals the Lean transaction semantics |
| [`certified_core_chain_step_preserves_globalInv`](Percolator/Verify/TypedCertifiedCore.lean#L71) | The global invariant survives the machine step with **no `WaveHandlers` premise** (`PromiseCoreWaveHandlersLiq.core_wave_handlers` is supplied internally), **additionally given** stack-relocation agreement |
| [`certified_core_full_cursor_replay_chain_step`](Percolator/Verify/TypedCertifiedCore.lean#L105) | The invariant-preserving step stated from a `FullCursorReplayCertificate` with **no `WaveHandlers` premise**, **still given** `SourceCorrespondenceOn`, `CursorRuntimeInput`, `CursorSourceObligations` and `StackSpAccAgreement` |

For multi-step Core histories on a checked ELF, [`certified_core_trace_preserves_globalInv`](Percolator/Verify/PromiseCertifiedForward.lean#L348)
and [`certified_core_trace_no_unauthorized_outflow`](Percolator/Verify/PromiseCertifiedForward.lean#L356) likewise take no
`WaveHandlers` premise.

**Still parameters, not discharged (`#169`):** the artifact `art`, the replay certificate together with its source,
input and runtime obligations (`SourceCorrespondenceOn` from Lean `dispatch` to compiler IR, `CursorRuntimeInput`,
`CursorSourceObligations`), the per-input `CheckedCursorRuntimeObligations` and `StackSpAccAgreement`. No concrete
artifact for `percolator.so` is constructed in Lean. Non-vacuity is shown on toy programs only
([`cursor_strict_discharge_nonvacuous`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L198),
[`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128)).

**Outside the model:** the Agave loader, interpreter and JIT; that the deployed bytes are this ELF; that the
upgrade authority has been removed; the quote mint's freeze and Token-2022 policy.

### Multi-Step Ledger Trace Scope (`#229`, `#245`)

- **Audit reachable-state inductive (`CoreAuditReachable`):** [`Percolator/Core/Audit/Ledger.lean`](Percolator/Core/Audit/Ledger.lean) defines `CoreAuditReachable` from Genesis `InitDex` carrying `auditLedgerFunds` inductively with **zero** per-step `VaultLive` re-assumption. C13 (`CoreBucketVaultLedger`), C14 (`PflMarginHeaderLedger`), and unconditional P6 (`WithdrawCollateralIMReachable`, composing C14 directly into Op 7) hold over every `CoreAuditReachable` state. The inductive also follows other programs' instructions (`otherProgram`) and SPL Token instructions (`splToken`, assuming `splTokenLamportRule` of the deployed token program); it does not cover a vault freeze under `allowFreeze = 1`, Core entered by CPI, CPIs writing accounts the outer program does not own, or a Token-2022 `InitDex` of another DEX.
- **Op 23 (`TradeWithMatcher`) trace disjunction & Agave semantics:** Both `CoreAuditReachable.coreStep` and `CorePostGenesisTrace.core` accept Op 23 under the disjunction matching `invokeMatcher_owner_kept`: **either** (a) pre-state `matcherCtx` (slot 5) has at least one nonzero byte (under the `CpiPolicyAgave` model alone), **or** (b) `MatcherCtxZeroAtExit` (`matcherCtxZeroAtExit`) holds. **Model note:** the first disjunct holds under the pinned `CpiPolicyAgave` model (`ChainExt.lean:684` checks `memAllZero` against CPI-entry memory), whereas real Agave checks zeroed data at `assign` time after deserialization (a callee could zero the data, then `assign`), so it is a model-level guarantee, not an unconditional real-Agave runtime rule. **Agave note:** In real Agave, a matcher that `assign`s a zeroed context account to a new owner could subsequently CPI that new owner to write nonzero bytes before returning, so zero data at CPI exit is **not** an Agave rule — `MatcherCtxZeroAtExit` is honestly named as an extra non-Agave matcher-CPI assumption needed only for all-zero pre-state `matcherCtx`.
- **External SPL scope (`TransferChecked` only):** `CorePostGenesisTrace.externalSplTransfer` covers non-native owner-signed classic SPL **`TransferChecked` only** (not raw SPL `Transfer`, wrapped-SOL native SPL transfers, or arbitrary external SPL instructions, which remain on raw `LedgerTrace.external` with its explicit `token` premise).
