# Human Auditor's Guide to the Typed Core (`percolator-lean` v2)

> **Purpose:** This guide maps every struct, byte offset, internal kernel, and instruction handler of the **3,042-line core on-chain program** ([`Percolator/Layout.lean`](Percolator/Layout.lean) `464` + the typed core in [`Percolator/Core/`](Percolator/Core/) `2,578`) to its machine-checked specification, invariant theorems, and LiteSVM runtime tests.
>
> **No proof bodies need to be read by a human auditor.** The Lean 4 kernel (`leanprover/lean4:v4.36.0`) together with [`Percolator/Verify/TypedHygieneCheck.lean`](Percolator/Verify/TypedHygieneCheck.lean) verifies every proof body on `lake build`, rejects `sorry`, rejects non-standard axioms outside `[propext, Classical.choice, Quot.sound]`, and rejects unconstrained existentials. For what each theorem assumes and what is **not** proven, read [`PROOFS.md`](PROOFS.md) and [`INVARIANTS.md`](INVARIANTS.md).

---

## 1. What a Human Auditor Actually Has to Read

Assuming trust in the Lean 4 kernel, the pinned `lean-svm` world model (`24dcb4613872e17d7a796bc093d31999d5f03157`), and the `--certify` compiler pipeline, the audit surface is the on-chain source plus the statements (not proofs) of the headline theorems:

| Layer | Files / Scope | Raw LoC | Human Audit Role |
|---|---|---:|---|
| **A. Core On-Chain Program** | [`Layout.lean`](Percolator/Layout.lean) (`464`) + [`Core/Kernels.lean`](Percolator/Core/Kernels.lean) (`1,156`) + [`Core/SimpleOps.lean`](Percolator/Core/SimpleOps.lean) (`354`) + [`Core/VaultOps.lean`](Percolator/Core/VaultOps.lean) (`274`) + [`Core/TradeAndLiqOps.lean`](Percolator/Core/TradeAndLiqOps.lean) (`730`) + [`Core/Dispatch.lean`](Percolator/Core/Dispatch.lean) (`64`, `dispatch` and `entrypoint`) | **`3,042`** | **Primary audit target**: exact byte layouts, constants, accounting, and all 21 instruction handlers. |
| **B. Trust base & hygiene** | [`TypedHygieneCheck.lean`](Percolator/Verify/TypedHygieneCheck.lean) (`137`), [`TypedWorld`](Percolator/Verify/TypedChainComposition.lean#L312) (assumption structure) | `~170` | Which namespaces are audited for axioms/existentials, and the `TypedWorld` hypotheses (off-curve vault PDA, signer authenticity). |
| **C. Headline statements** | [`TypedComposition.lean`](Percolator/Verify/TypedComposition.lean) (`120`), [`TypedFrozenAndGenesis.lean`](Percolator/Verify/TypedFrozenAndGenesis.lean), [`TypedProofBAndD.lean`](Percolator/Verify/TypedProofBAndD.lean), and [`AbstractCore21TierA.lean`](Percolator/Verify/AbstractCore21TierA.lean) (unified 21-opcode Tier-A custody, frozen rules, and outflow characterization) | statements only | **What is proved**: 5-bucket conservation, no unauthorized outflow, frozen market rules, cross-market isolation. |
| **D. Kernel / handler specs** | `Percolator/Verify/Typed*Specs.lean`, `TypedKernelInv{Mkt,Pfl}.lean`, `Typed{Simple,Vault,TradeWire1,TradeWire2,TradeWire3}*.lean`, `Pure*.lean` (pure models) | — | Per-kernel and per-handler specifications (tables in §3–§4). |
| **E. Machine-checked proof bodies** | 44 `Typed*` + 4 `Pure*` modules under `Percolator/Verify/` (`~75,500` lines total) | — | Checked mechanically by Lean 4 + `TypedHygieneCheck`; zero trust required. |
| **F. 8 companion programs** | `Percolator/{Matcher,OracleAdapter,RewardModule,InsuranceModule,PercolatorVault,LimitMatcher,OracleAmmMatcher,EwmaOracle}.lean` | `6,635` | Out of the core's trust base (the core holds no companion key); specs in `TypedCompanionSuite`, `TypedCompanionFixes`, `AbstractCompanion{Oco,LimitRetrace,EwmaCrank,EwmaState,Matchers}`, and the per-module `Typed*Specs` files. |
| **G. `lean-svm` runtime & Agave model** | pinned `lean-svm` `24dcb4613872e17d7a796bc093d31999d5f03157` | — | Agave/sBPF world model; trusted. |

---

## 2. `Layout.lean` Struct-by-Struct Map


All four on-chain account structures are zero-copy fixed-size byte buffers declared with `svm_struct` in [`Layout.lean`](Percolator/Layout.lean), validated at compile time by [`layout_sizes_valid`](Percolator/Layout.lean#L401) (`by decide`), and tied to the typed offsets by the `*_offsets_rfl` theorems.

> **Precision Note:** Each `Portfolio` (`976` B) consists of a `144`-byte header plus `8` (`MAX_LEGS`) × `104`-byte `Leg` slots (`PflOff.legStride = 104`, `144 + 8 × 104 = 976`, `LegOff.lockedMm (96) + 8 = 104`).

### 2.1 `Dex` (`DexOff`, `136` B, magic `"PDEX"` `0x58454450`, version `2`)
* [`Layout.lean#L112-L127` (`Dex`)](Percolator/Layout.lean#L112-L127) (`svm_struct Dex`) · ABI parity: [`dex_offsets_rfl`](Percolator/Layout.lean#L338) (`rfl`)
* Invariants: 5-bucket `C + I + R + F + B = V ≤ vaultTok.splAmount` is carried by [`TypedChainGlobalInvAt`](Percolator/Verify/TypedChainComposition.lean#L268) and proved chain-wide by [`TypedComposition.vault_never_insolvent`](Percolator/Verify/TypedComposition.lean#L64); birth-frozen `quoteMint` / `vaultPda` are covered by [`AuthFrozen`](Percolator/Verify/TypedChainComposition.lean#L283).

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
* [`Layout.lean#L131-L175` (`Market`)](Percolator/Layout.lean#L131-L175) (`svm_struct Market`) · ABI parity: [`market_offsets_rfl`](Percolator/Layout.lean#L350) (`rfl`, alias `market_abi`)
* Invariants: [`MktGlobalInv`](Percolator/Verify/TypedChainComposition.lean#L239) (ADL indices `≤ ADL_ONE`, `maxFrontBps ≤ 10_000`, PotMutex `realizedPool = 0 ∨ insFronted = 0`, front-counter identity); birth-frozen rule fields via [`mktFrozenFields`](Percolator/Verify/TypedChainComposition.lean#L265) / [`AuthFrozen`](Percolator/Verify/TypedChainComposition.lean#L283) and [`TypedFrozenAndGenesis.market_rules_frozen_trace_unconditional`](Percolator/Verify/TypedFrozenAndGenesis.lean#L151); per-kernel frames in [`TypedKernelInvMkt`](Percolator/Verify/TypedKernelInvMkt.lean).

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
* [`Layout.lean#L178-L188` (`PortfolioHeader`)](Percolator/Layout.lean#L178-L188) (`svm_struct PortfolioHeader`), [`portfolioLayout`](Percolator/Layout.lean#L207) · ABI parity: [`portfolio_offsets_rfl`](Percolator/Layout.lean#L378) (`rfl`, alias `portfolio_abi`), [`portfolioLayout_totalSize`](Percolator/Layout.lean#L397)
* Invariants: [`PflMmExact`](Percolator/Verify/TypedChainComposition.lean#L233) (`totalLockedMm`, `totalMm`, `totalIm` equal the per-leg sums) and the `lockedMm` frame [`syncLegMargins_preserves_lockedMm`](Percolator/Verify/TypedKernelInvPfl.lean#L29).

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
* [`Layout.lean#L191-L204` (`Leg`)](Percolator/Layout.lean#L191-L204) (`svm_struct Leg`) · sizes: [`layout_sizes_valid`](Percolator/Layout.lean#L401) (`by decide`)
* Invariants: per-leg `lockedMm` firewall and leg-slot frames in [`TypedKernelInvPfl`](Percolator/Verify/TypedKernelInvPfl.lean) (`creditLegRaw_preserves_inv` [`#L253` (`creditLegRaw_preserves_inv`)](Percolator/Verify/TypedKernelInvPfl.lean#L253), `debitLegRaw_preserves_inv` [`#L257` (`debitLegRaw_preserves_inv`)](Percolator/Verify/TypedKernelInvPfl.lean#L257)).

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

## 3. Typed Core Internal Kernel Table

Every internal helper of the typed core maps to compiled-execution specifications or invariant frames in `Percolator/Verify/`. The Core column links the first symbol of each group (start line in the current worktree).

| Core symbol(s) | Core location | Compiled specs / invariant frames |
|---|---|---|
| `pubkeyIsZero`, `checkTokenProg`, `checkSysProg`, `checkDexVaultAndMint`, `loadOptU8`, `loadOptU64`, `checkFundingCfg`, `getClockSlot`, `zeroWordsLoop`, `checkOracleFresh` | [`Kernels.lean#L48` (`pubkeyIsZero`)](Percolator/Core/Kernels.lean#L48) | [`TypedGeneralLiveness.lean#L17` (`pubkeyIsZero_eq`)](Percolator/Verify/TypedGeneralLiveness.lean#L17), [`TypedLiqMode1.lean#L64` (`loadOptU8_pure`)](Percolator/Verify/TypedLiqMode1.lean#L64), [`TypedKernelSpecs.lean#L693` (`zeroWordsLoop_eq`)](Percolator/Verify/TypedKernelSpecs.lean#L693), [`TypedTradeWire3.lean#L237` (`checkOracleFresh_pure`)](Percolator/Verify/TypedTradeWire3.lean#L237) |
| `sweepResolvedDust` | [`Kernels.lean#L120` (`sweepResolvedDust`)](Percolator/Core/Kernels.lean#L120) | [`TypedKernelInvMkt.lean#L150` (`sweepResolvedDust_preserves_inv`)](Percolator/Verify/TypedKernelInvMkt.lean#L150) |
| `legPtrAt`, `findLegLoop`, `findEmptySlotLoop` | [`Kernels.lean#L164` (`legPtrAt`)](Percolator/Core/Kernels.lean#L164) | [`TypedKernelSpecs.lean#L247` (`legPtrAt_eq`)](Percolator/Verify/TypedKernelSpecs.lean#L247), [`TypedKernelSpecs.lean#L645` (`findLegLoop_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L645), [`TypedKernelSpecs.lean#L656` (`findEmptySlotLoop_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L656) |
| `mulDiv64CeilSat`, `mulDiv64Sat`, `satAddGain`, `creditSatGain` | [`Kernels.lean#L226` (`mulDiv64CeilSat`)](Percolator/Core/Kernels.lean#L226) | [`TypedKernelSpecs.lean#L404` (`mulDiv64CeilSat_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L404), [`TypedKernelSpecs.lean#L384` (`mulDiv64Sat_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L384), [`TypedKernelSpecs.lean#L1431` (`satAddGain_toNat`)](Percolator/Verify/TypedKernelSpecs.lean#L1431), [`TypedKernelSpecs.lean#L1439` (`creditSatGain_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L1439) |
| `effQtyCeil`, `legCloseCap`, `adlDustMargin` | [`Kernels.lean#L238` (`effQtyCeil`)](Percolator/Core/Kernels.lean#L238) | [`TypedKernelSpecs.lean#L572` (`effQtyCeil_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L572), [`TypedKernelSpecs.lean#L577` (`legCloseCap_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L577), [`TypedKernelSpecs.lean#L455` (`adlDustMargin_toNat`)](Percolator/Verify/TypedKernelSpecs.lean#L455) |
| `computeMarginReq`, `computeMarginWithFloor`, `computeMarginWithAdlFloor` | [`Kernels.lean#L273` (`computeMarginReq`)](Percolator/Core/Kernels.lean#L273) | [`TypedKernelSpecs.lean#L430` (`computeMarginReq_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L430), [`TypedKernelSpecs.lean#L441` (`computeMarginWithFloor_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L441), [`TypedKernelSpecs.lean#L462` (`computeMarginWithAdlFloor_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L462) |
| `verifyLegFreshAgainstMkt`, `findMktInArrLoop`, `findMktInTrailLoop`, `verifyLegMktFresh`, `checkAllLegsFreshLoop`, `requirePortfolioIm` | [`Kernels.lean#L297` (`verifyLegFreshAgainstMkt`)](Percolator/Core/Kernels.lean#L297) | [`TypedKernelSpecs.lean#L809` (`verifyLegFreshAgainstMkt_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L809), [`TypedTradeAndLiqSpecs.lean#L40` (`findMktInArrLoop_pure`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L40), [`TypedTradeAndLiqSpecs.lean#L49` (`findMktInTrailLoop_readback`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L49), [`TypedTradeAndLiqSpecs.lean#L75` (`verifyLegMktFresh_spec`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L75), [`TypedKernelSpecs.lean#L780` (`checkAllLegsFreshLoop_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L780), [`TypedLiqMode1.lean#L39` (`requirePortfolioIm_stack`)](Percolator/Verify/TypedLiqMode1.lean#L39) |
| `findOrAllocLegSlot`, `freeLegIfEmpty`, `checkAllLegsFlatLoop` | [`Kernels.lean#L425` (`findOrAllocLegSlot`)](Percolator/Core/Kernels.lean#L425) | [`TypedTradeWire3.lean#L356` (`findOrAllocLegSlot_pres`)](Percolator/Verify/TypedTradeWire3.lean#L356), [`TypedKernelSpecs.lean#L743` (`freeLegIfEmpty_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L743), [`TypedKernelSpecs.lean#L667` (`checkAllLegsFlatLoop_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L667) |
| `deriveAdlU64`, `proportionalRawRedU64`, `postAdlRawAddU64`, `proportionalOiForRawU64`, `legEffectiveQty` | [`Kernels.lean#L485` (`deriveAdlU64`)](Percolator/Core/Kernels.lean#L485) | [`TypedKernelSpecs.lean#L472` (`deriveAdlU64_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L472), [`TypedKernelSpecs.lean#L514` (`proportionalRawRedU64_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L514), [`TypedKernelSpecs.lean#L525` (`postAdlRawAddU64_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L525), [`TypedKernelSpecs.lean#L520` (`proportionalOiForRawU64_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L520), [`TypedKernelSpecs.lean#L591` (`legEffectiveQty_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L591) |
| `closeSingleLegSide` | [`Kernels.lean#L495` (`closeSingleLegSide`)](Percolator/Core/Kernels.lean#L495) | [`TypedKernelInvMkt.lean#L112` (`closeSingleLegSide_preserves_inv`)](Percolator/Verify/TypedKernelInvMkt.lean#L112), [`TypedKernelInvMkt.lean#L112` (`closeSingleLegSide_preserves_inv`)](Percolator/Verify/TypedKernelInvMkt.lean#L112) |
| `syncLegMargins` | [`Kernels.lean#L559` (`syncLegMargins`)](Percolator/Core/Kernels.lean#L559) | [`TypedKernelSpecs.lean#L1109` (`syncLegMargins_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L1109), [`TypedKernelInvPfl.lean#L29` (`syncLegMargins_preserves_lockedMm`)](Percolator/Verify/TypedKernelInvPfl.lean#L29) |
| `creditMarketFromLoser` | [`Kernels.lean#L611` (`creditMarketFromLoser`)](Percolator/Core/Kernels.lean#L611) | [`TypedKernelSpecs.lean#L325` (`creditMarketFromLoser_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L325), [`TypedKernelInvMkt.lean#L16` (`creditMarketFromLoser_preserves_mktInv`)](Percolator/Verify/TypedKernelInvMkt.lean#L16) |
| `realizeFrontedPnl`, `realizeWinnerPnl` | [`Kernels.lean#L625` (`realizeFrontedPnl`)](Percolator/Core/Kernels.lean#L625) | [`TypedKernelSpecs.lean#L908` (`realizeFrontedPnl_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L908), [`TypedKernelSpecs.lean#L977` (`realizeWinnerPnl_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L977) |
| `writeOffShortfall` | [`Kernels.lean#L697` (`writeOffShortfall`)](Percolator/Core/Kernels.lean#L697) | [`TypedKernelSpecs.lean#L1038` (`writeOffShortfall_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L1038), [`AbstractBufferShortfallKernels.lean#L255` (`compiled_bankruptcy_settle_buffer_charge_exact`)](Percolator/Verify/AbstractBufferShortfallKernels.lean#L255), [`AbstractBufferShortfall.lean#L227` (`compiled_core21_buffer_shortfall_trace_conservation`)](Percolator/Verify/AbstractBufferShortfall.lean#L227) |
| `settleFirewallLoss` | [`Kernels.lean#L760` (`settleFirewallLoss`)](Percolator/Core/Kernels.lean#L760) | [`TypedKernelSpecs.lean#L1421` (`settleFirewallLoss_spec`)](Percolator/Verify/TypedKernelSpecs.lean#L1421), [`AbstractBufferShortfallKernels.lean#L112` (`compiled_bankruptcy_firewall_buffer_charge_exact`)](Percolator/Verify/AbstractBufferShortfallKernels.lean#L112) |
| `settleAndRefreshLeg` | [`Kernels.lean#L793` (`settleAndRefreshLeg`)](Percolator/Core/Kernels.lean#L793) | [`TypedKernelSpecs.lean#L1621` (`settleAndRefreshLeg_core`)](Percolator/Verify/TypedKernelSpecs.lean#L1621), [`TypedKernelInvMkt.lean#L180` (`settleAndRefreshLeg_preserves_inv`)](Percolator/Verify/TypedKernelInvMkt.lean#L180) |
| `applyExecSpread`, `creditTradeFee`, `creditLegRaw`, `debitLegRaw`, `sideCapAndRedU64` | [`Kernels.lean#L830` (`applyExecSpread`)](Percolator/Core/Kernels.lean#L830) | [`TypedTradeWire3.lean#L1281` (`spread_qrule`)](Percolator/Verify/TypedTradeWire3.lean#L1281), [`TypedTradeWire3.lean#L1186` (`fee_flow`)](Percolator/Verify/TypedTradeWire3.lean#L1186), [`TypedKernelInvPfl.lean#L253` (`creditLegRaw_preserves_inv`)](Percolator/Verify/TypedKernelInvPfl.lean#L253), [`TypedKernelInvPfl.lean#L257` (`debitLegRaw_preserves_inv`)](Percolator/Verify/TypedKernelInvPfl.lean#L257), [`AbstractCensorshipBounds.lean#L234` (`sideCapAndRedU64_spec`)](Percolator/Verify/AbstractCensorshipBounds.lean#L234) |
| `bilateralReduceCore` | [`Kernels.lean#L904` (`bilateralReduceCore`)](Percolator/Core/Kernels.lean#L904) | [`TypedKernelInvPfl.lean#L391` (`bilateralReduceCore_preserves_inv`)](Percolator/Verify/TypedKernelInvPfl.lean#L391) |
| `tradeCore` (`@[noinline]`), `legCloseCapU64`, `tradeNettedCore` (`@[noinline]`) | [`Kernels.lean#L965` (`tradeCore`)](Percolator/Core/Kernels.lean#L965) | [`TypedTradeWire3.lean#L1458` (`tradeCore_spec`)](Percolator/Verify/TypedTradeWire3.lean#L1458), [`TypedTradeWire3.lean#L232` (`legCloseCapU64_qrule`)](Percolator/Verify/TypedTradeWire3.lean#L232), [`TypedTradeWire3.lean#L1511` (`tradeNettedCore_spec`)](Percolator/Verify/TypedTradeWire3.lean#L1511) |
| `applySidePay` | [`SimpleOps.lean#L152` (`applySidePay`)](Percolator/Core/SimpleOps.lean#L152) | [`TypedAdlSafety.lean#L83` (`applySidePay_usd_roundtrip_bleed_bound`)](Percolator/Verify/TypedAdlSafety.lean#L83) |
| `validateMatcherHeader`, `validateMatcherLeg`, `cpiCallMatcher` | [`TradeAndLiqOps.lean#L470` (`validateMatcherHeader`)](Percolator/Core/TradeAndLiqOps.lean#L470) | [`TypedTradeWire3.lean#L3035` (`handleTradeWithMatcher_pres`)](Percolator/Verify/TypedTradeWire3.lean#L3035) |
| `checkDistinctMarketIdLoop`, `prepMatcherOffersLoop`, `settleMatcherOffersLoop` | [`TradeAndLiqOps.lean#L518` (`checkDistinctMarketIdLoop`)](Percolator/Core/TradeAndLiqOps.lean#L518) | [`TypedTradeWire3.lean#L2051` (`prepMatcherOffersLoop_spec`)](Percolator/Verify/TypedTradeWire3.lean#L2051), [`TypedTradeAndLiqSpecs.lean#L487` (`settleMatcherOffersLoop_spec`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L487), [`TypedTradeWire3.lean#L2252` (`settleMatcherOffersLoop_spec_full`)](Percolator/Verify/TypedTradeWire3.lean#L2252) |

---

## 4. All 21 Live Opcodes + Dead Opcodes 1-to-1 Audit Matrix

[`Core.dispatch`](Percolator/Core/Dispatch.lean#L12) routes byte `ix[0]` to the 21 live handlers and rejects dead opcodes (`1, 3, 15, 18, 20, ≥26`) with `PErr.invalidInstruction` (`123`); [`Core.entrypoint`](Percolator/Core/Dispatch.lean#L61) wraps it with `SolanaM.runEntry`.

- **Dispatcher structure**: [`dispatch_cases`](Percolator/Verify/TypedChainComposition.lean#L171) splits a successful run into the 21 opcode/handler pairs; [`dispatch_eq_route`](Percolator/Verify/TypedChainComposition.lean#L120), [`dispatch_invalid_opcodes_err`](Percolator/Verify/TypedChainComposition.lean#L128), [`dispatch_empty_ix_err`](Percolator/Verify/TypedChainComposition.lean#L140).
- **Per-handler preservation** (`handle*_pres`, `HandlerPres w op`): discharged unconditionally for all 21 ops and assembled by [`TypedComposition.waveHandlers`](Percolator/Verify/TypedComposition.lean#L44) (zero extra hypotheses).
- **Whole-dispatch invariants** for Agave traces with [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L614) coverage (`VaultSeedScope` requires the slot-0 DEX key to lie in `w.vaultSeedDomain` on every succeeding outflow opcode `7, 9, 12, 21, 25`: `WithdrawCollateral`, `WithdrawInsurance`, `Liquidate`, `ClaimReward`, `WithdrawBuffer`) include DEX counter conservation,
  vault backing, outflow opcode membership, and the telescoping ledger.
  [`TypedComposition`](Percolator/Verify/TypedComposition.lean)
- **Finite account sums** additionally tie live portfolio and market credits to the DEX counters.
  Preservation of these sums across all successful Core opcodes is open.
  [`TypedChainSums`](Percolator/Verify/TypedChainSums.lean)
- **Not proven** (see [`PROOFS.md`](PROOFS.md)): `MarketPnlSolvent` after every opcode (counterexamples in [`TypedPnlSolvent`](Percolator/Verify/TypedPnlSolvent.lean)).

| Op | Handler | Core handler | Preservation (`handle*_pres`) | Compiled handler spec |
|---:|---|---|---|---|
| **0** | `handleInitDex` | [Source][t22-1] | [Proof][t22-2] | [Spec][t22-3] |
| **2** | `handleCreateMarket` | [Source][t22-4] | [Proof][t22-5] | [Spec][t22-6] |
| **4** | `handleUpdateOracle` | [Source][t22-7] | [Proof][t22-8] | [Spec][t22-9] |
| **5** | `handleInitPortfolio` | [Source][t22-10] | [Proof][t22-11] | [Spec][t22-12] |
| **6** | `handleDepositCollateral` | [Source][t22-13] | [Proof][t22-14] | [Spec][t22-15] |
| **7** | `handleWithdrawCollateral` | [Source][t22-16] | [Proof][t22-17] | [Spec][t22-18] |
| **8** | `handleDepositInsurance` | [Source][t22-19] | [Proof][t22-20] | [Spec][t22-21] |
| **9** | `handleWithdrawInsurance` | [Source][t22-22] | [Proof][t22-23] | [Spec][t22-24] |
| **10** | `handleRefreshLeg` | [`TradeAndLiqOps.lean#L75` (`handleRefreshLeg`)](Percolator/Core/TradeAndLiqOps.lean#L75) | [`TypedTradeWire1.lean#L1159` (`handleRefreshLeg_pres`)](Percolator/Verify/TypedTradeWire1.lean#L1159) | [`TypedTradeAndLiqSpecs.lean#L327` (`handleRefreshLeg_spec`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L327) |
| **11** | `handleTrade` | [`TradeAndLiqOps.lean#L123` (`handleTrade`)](Percolator/Core/TradeAndLiqOps.lean#L123) | [`TypedTradeWire3.lean#L3022` (`handleTrade_pres`)](Percolator/Verify/TypedTradeWire3.lean#L3022) | [`TypedTradeAndLiqSpecs.lean#L183` (`handleTrade_spec`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L183) |
| **12** | `handleLiquidate` | [`TradeAndLiqOps.lean#L186` (`handleLiquidate`)](Percolator/Core/TradeAndLiqOps.lean#L186) | [`TypedTradeWire2.lean#L544` (`handleLiquidate_pres`)](Percolator/Verify/TypedTradeWire2.lean#L544) | [`TypedTradeAndLiqSpecs.lean#L233` (`handleLiquidate_spec`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L233) |
| **13** | `handleClearDeadLeg` | [`TradeAndLiqOps.lean#L382` (`handleClearDeadLeg`)](Percolator/Core/TradeAndLiqOps.lean#L382) | [`TypedTradeWire1.lean#L1302` (`handleClearDeadLeg_pres`)](Percolator/Verify/TypedTradeWire1.lean#L1302) | [`TypedTradeAndLiqSpecs.lean#L433` (`handleClearDeadLeg_spec`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L433) |
| **14** | `handleStartWindDown` | [Source][t22-25] | [Proof][t22-26] | [Spec][t22-27] |
| **16** | `handleResolveMarket` | [Source][t22-28] | [Proof][t22-29] | [Spec][t22-30] |
| **17** | `handleClaimResolved` | [`TradeAndLiqOps.lean#L431` (`handleClaimResolved`)](Percolator/Core/TradeAndLiqOps.lean#L431) | [`TypedTradeWire1.lean#L1085` (`handleClaimResolved_pres`)](Percolator/Verify/TypedTradeWire1.lean#L1085) | [`TypedTradeAndLiqSpecs.lean#L286` (`handleClaimResolved_spec`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L286) |
| **19** | `handleCloseAccount` | [Source][t22-31] | [Proof][t22-32] | [Spec][t22-33] |
| **21** | `handleClaimReward` | [Source][t22-34] | [Proof][t22-35] | [Spec][t22-36] |
| **22** | `handleSetPortfolioMatcher` | [Source][t22-37] | [Proof][t22-38] | [Spec][t22-39] |
| **23** | `handleTradeWithMatcher` | [`TradeAndLiqOps.lean#L660` (`handleTradeWithMatcher`)](Percolator/Core/TradeAndLiqOps.lean#L660) | [`TypedTradeWire3.lean#L3035` (`handleTradeWithMatcher_pres`)](Percolator/Verify/TypedTradeWire3.lean#L3035) | [`TypedTradeAndLiqSpecs.lean#L509` (`handleTradeWithMatcher_spec`)](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L509) |
| **24** | `handleDepositBuffer` | [Source][t22-40] | [Proof][t22-41] | [Spec][t22-42] |
| **25** | `handleWithdrawBuffer` | [Source][t22-43] | [Proof][t22-44] | [Spec][t22-45] |
| **Dead** (`1,3,15,18,20,≥26`) | `SolanaM.fail PErr.invalidInstruction` (`123`) | [`Dispatch.lean#L12` (`dispatch`)](Percolator/Core/Dispatch.lean#L12) | [`TypedChainComposition.lean#L128` (`dispatch_invalid_opcodes_err`)](Percolator/Verify/TypedChainComposition.lean#L128) (`dispatch_invalid_opcodes_err`) | [`TypedChainComposition.lean#L171` (`dispatch_cases`)](Percolator/Verify/TypedChainComposition.lean#L171) (`dispatch_cases`) |

Wind-down and liveness theorems for Ops 13/14/16/17/7 are in [`TypedWindDownAndLiveness`](Percolator/Verify/TypedWindDownAndLiveness.lean), [`TypedWindDownTrace`](Percolator/Verify/TypedWindDownTrace.lean), [`TypedOutageExit`](Percolator/Verify/TypedOutageExit.lean), [`TypedMultiMarketOutageExit`](Percolator/Verify/TypedMultiMarketOutageExit.lean), [`TypedGeneralLiveness`](Percolator/Verify/TypedGeneralLiveness.lean), and [`AbstractWindDownGenesisFull`](Percolator/Verify/AbstractWindDownGenesisFull.lean) (where [`winddown_composed_exit_from_genesis_book`](Percolator/Verify/AbstractWindDownGenesisFull.lean#L47) requires an initial single-state [`BookMarginFits`](Percolator/Verify/AbstractWindDownDynProbe.lean#L49) premise rather than being unconditional across arbitrary 64-bit margin overflows); liquidation in `TypedLiq*`; census/ADL bounds in [`AbstractCensorshipBounds`](Percolator/Verify/AbstractCensorshipBounds.lean) and [`TypedAdlSafety`](Percolator/Verify/TypedAdlSafety.lean).

**Exact-rule theorems (`TypedCoreExactRules`, Tier D on the compiled handlers):** Op 2 birth rules [`TypedCoreExactRules.handleCreateMarket_birth_rules`](Percolator/Verify/TypedCoreExactRules.lean#L281); Op 4 funding cap, empty-market snap and `k` update [`TypedCoreExactRules.handleUpdateOracle_funding_and_snap`](Percolator/Verify/TypedCoreExactRules.lean#L490) proves the combined `|Δprice| + fundE6` clamp and, for `¬empty ∧ fundingCfg ≠ 0`, the birth-frozen `maxFund8hBps` rate with elapsed slots capped at 720,000 (80h): `funding.toNat ≤ pre.markPrice.toNat * (((pre.fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * min (s.slot - pre.lastOracleSlot).toNat 720000) / (10^6 * 72000)`. Core performs one `mulDiv64` floor over `oldPrice · (maxFund8hBps · 100) · dtCap / (10^6 · 72000)`, then takes the minimum with the remaining move budget, so the single-fraction bound follows. Funding is forced to 0 only when `fundingCfg = 0` or all four of `oiLong, oiShort, rawBasisLong, rawBasisShort` are 0; Op 12 trigger and exact fee [`TypedCoreExactRules.handleLiquidate_trigger_and_exact_fee`](Percolator/Verify/TypedCoreExactRules.lean#L668), healthy-victim rejection [`TypedCoreExactRules.handleLiquidate_rejects_healthy_victim`](Percolator/Verify/TypedCoreExactRules.lean#L739), sibling freshness [`TypedCoreExactRules.op12_anti_selective_sibling_fresh`](Percolator/Verify/TypedCoreExactRules.lean#L974); mode-0 #46 `ADL_MIN` / wind-down [`TypedCoreExactRules.handleLiquidate_active_preserves_adl_min_or_winddown`](Percolator/Verify/TypedCoreExactRules.lean#L939); `applySidePay` roundtrip/reduced bounds [`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip`](Percolator/Verify/TypedCoreExactRules.lean#L140), [`TypedCoreExactRules.compiled_applySidePay_unreduced_roundtrip_short`](Percolator/Verify/TypedCoreExactRules.lean#L169), [`TypedCoreExactRules.compiled_applySidePay_reduced_bound`](Percolator/Verify/TypedCoreExactRules.lean#L155), [`TypedCoreExactRules.compiled_applySidePay_reduced_bound_short`](Percolator/Verify/TypedCoreExactRules.lean#L184); Op 11 open-arm spread band [`TypedCoreExactRules.handleTrade_open_arm_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L1228) (via [`TypedCoreExactRules.tradeCore_mode0_spread_band`](Percolator/Verify/TypedCoreExactRules.lean#L1203), [`TypedCoreExactRules.applyExecSpread_clamp_band`](Percolator/Verify/TypedCoreExactRules.lean#L1124)), fee formula [`TypedCoreExactRules.computeMarginReq_exact`](Percolator/Verify/TypedCoreExactRules.lean#L1113); Op 23 [`TypedCoreExactRules.handleTradeWithMatcher_binds_limit_and_buy`](Percolator/Verify/TypedCoreExactRules.lean#L1079). Honest scope: the spread band is proved for the mode-0 open arm only; the mode-1 / Op 23 spread band and the end-to-end trade-fee charge remain kernel/test coverage.

**LiteSVM column:** runtime coverage lives in [`svm-runner/src/main.rs`](svm-runner/src/main.rs) (17 suites) and [`svm-runner/src/boring_tests.rs`](svm-runner/src/boring_tests.rs) (67 `#[test]` functions, counted from source, not re-run for this document).

---

## 5. Independent Verification Checklist

An external auditor can reproduce the proofs, the certified ELFs and the tests with these commands:

1. **Verify all Lean 4 proofs and the hygiene audit** (axioms limited to `[propext, Classical.choice, Quot.sound]`, no `sorry`, no unconstrained existentials, audited by `TypedHygieneCheck`):
   ```bash
   lake build
   ```

2. **Compile and `--certify` the typed core** (the core entry module is `Percolator.Core.Dispatch`, entrypoint `Percolator.Core.entrypoint`; the 10 companions and 2 fixtures are built the same way in [`scripts/build-and-test.sh`](scripts/build-and-test.sh)):
   ```bash
   lake build lean-svm:lean-svm && \
     LEAN_PATH=".lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean" \
     .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Core.Dispatch Percolator.Core.entrypoint -o build/percolator.so --certify && \
     sha256sum build/percolator.so
   ```
   Expected sizes and SHA-256 digests (`expectedElfSize`, `expectedSha256Hex`) for the 12 `TypedCertified*` targets are recorded in `Percolator/Verify/TypedCertified*.lean`; recompute `build/*.so` locally to verify against your build.

3. **Run the full pipeline** (proofs, 13 `--certify` ELF targets = 11 production ELFs + 2 fixtures covering all 12 `TypedCertified*` leaves + `noop.so`, 17 LiteSVM suites, `cargo test --release`):
   ```bash
   ./scripts/build-and-test.sh
   ```

---

## 6. Certification & TCB Boundary

- **Proved:**
  - Executable Lean handler properties (`SolanaM` / `SvmState` specs, pure models, companion specs).
  - Core chain conservation (`C + I + R + F + B = V <= SPL`) and authorization (`unauthorisedOut = 0`) under modeled `TypedWorld` and [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L614) (outflow opcodes `7, 9, 12, 21, 25`).
  - `WaveHandlers` construction ([`TypedComposition.waveHandlers`](Percolator/Verify/TypedComposition.lean#L44)) across all 21 live Core opcodes.
  - Static strict compilation (`--certify` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh)) and reproducible ELF sizes / FIPS 180-4 SHA-256 digests (`expectedElfSize` / `expectedSha256Hex`) of all 12 `TypedCertified*` targets (plus `noop.so` from `Examples.Noop`, 13 ELFs total).
  - Helper-call runtime non-vacuity on a small IR program ([`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128), `depth = 1`, `initSp = STACK_MEM_LO + 4096`).
  - Conditional symbolic `ProgramMachine` refinement ([`TypedCertifiedElfBridge`](Percolator/Verify/TypedCertifiedElfBridge.lean) and the 12 `TypedCertified*` leaves wired in `#105`).
- **Currently parameterized / assumed (tracked by `#169` & `lean-svm#73`, and `#171`):**
  - Concrete `StrictElfArtifact` instantiation (`art`) for each of the 12 targets.
  - `SourceCorrespondence` (Lean `dispatch` / `handleEvil` → `Mono` IR).
  - Per-input `CursorScratchRuntimeObligations` for the 11 cursor-scratch targets (and direct-ABI `AbiRuntimeObligations` for `EvilMatcher`).
  - Canonical stack relocation (`StackSpAccAgreement` bridging `STACK_MEM_HI` `serializeTxWithCpi` to relocated `initSp` `serializeTxWithCpiSp`).
  - `VaultScopedTrace` seed-domain coverage (`VaultSeedScope`) on every successful outflow opcode (`7, 9, 12, 21, 25`).
  - Initial wind-down [`BookMarginFits`](Percolator/Verify/AbstractWindDownDynProbe.lean#L49) premise on [`winddown_composed_exit_from_genesis_book`](Percolator/Verify/AbstractWindDownGenesisFull.lean#L47).
  - Agave loader / interpreter / JIT external execution TCB outside `ProgramMachine` and `TypedWorld`.
  - Operational deployment facts (verifying on-chain ELF hashes, freezing/burning loader upgrade authority, quote-mint freeze / Token-2022 policy).
  - Arbitrary compositional 6-program security across Core, Vault, Insurance, Reward, Oracle, and Matcher (tracked by `#171`).

| Target | Binary (`expectedElfSize`) | Conditional Leaf | Proved (`ProgramMachine` / Lean) | Parameterized / Assumed (`#169`, `lean-svm#73`) |
|---|---|---|---|---|
| `Core` | `percolator.so` (`113,664` B) | [`TypedCertifiedCore.lean`](Percolator/Verify/TypedCertifiedCore.lean) | `WaveHandlers`, `VaultScopedTrace` (`7, 9, 12, 21, 25`), conditional `ProgramMachine` dispatch & `Chain` step | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations`, `StackSpAccAgreement` |
| `PercolatorVault` | `percolator_vault.so` (`63,656` B) | [`TypedCertifiedPercolatorVault.lean`](Percolator/Verify/TypedCertifiedPercolatorVault.lean) | Handler specs, conditional `ProgramMachine` Op 5/3 existence, unknown-op reject, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `InsuranceModule` | `insurance_module.so` (`28,056` B) | [`TypedCertifiedInsuranceModule.lean`](Percolator/Verify/TypedCertifiedInsuranceModule.lean) | Handler/share specs, conditional `ProgramMachine` withdraw existence, unknown-op reject, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `RewardModule` | `reward_module.so` (`38,280` B) | [`TypedCertifiedRewardModule.lean`](Percolator/Verify/TypedCertifiedRewardModule.lean) | Auction/claim specs, conditional `ProgramMachine` Op 4 claim liveness/solvency, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `GovernanceModule` | `governance_module.so` (`24,912` B) | [`TypedCertifiedGovernanceModule.lean`](Percolator/Verify/TypedCertifiedGovernanceModule.lean) | Escrow/vote specs, conditional `ProgramMachine` unlock liveness, unknown-op reject, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `IncentivesModule` | `incentives_module.so` (`38,760` B) | [`TypedCertifiedIncentivesModule.lean`](Percolator/Verify/TypedCertifiedIncentivesModule.lean) | Cap/epoch specs, conditional `ProgramMachine` claim liveness, unknown-op reject, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `OracleAdapter` | `oracle_adapter.so` (`25,152` B) | [`TypedCertifiedOracleAdapter.lean`](Percolator/Verify/TypedCertifiedOracleAdapter.lean) | Init/crank specs, conditional `ProgramMachine` init/crank soundness, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `OracleAmmMatcher` | `oracle_amm_matcher.so` (`35,472` B) | [`TypedCertifiedOracleAmmMatcher.lean`](Percolator/Verify/TypedCertifiedOracleAmmMatcher.lean) | Quote/risk specs, conditional `ProgramMachine` quote/config soundness, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `EwmaOracle` | `ewma_oracle.so` (`27,008` B) | [`TypedCertifiedEwmaOracle.lean`](Percolator/Verify/TypedCertifiedEwmaOracle.lean) | Init/crank/settle specs, conditional `ProgramMachine` init/crank soundness, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `Matcher` | `matcher.so` (`12,256` B) | [`TypedCertifiedMatcher.lean`](Percolator/Verify/TypedCertifiedMatcher.lean) | Config/quote specs, conditional `ProgramMachine` config/quote bounds, `Chain` commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `LimitMatcher` | `limit_matcher.so` (`20,168` B) | [`TypedCertifiedLimitMatcher.lean`](Percolator/Verify/TypedCertifiedLimitMatcher.lean) | Order/trigger specs, conditional `ProgramMachine` cancel/unknown-op/commit | `StrictElfArtifact`, `SourceCorrespondence`, `CursorScratchRuntimeObligations` |
| `EvilMatcher` | `evil_matcher.so` (`1,776` B, fixture) | [`TypedCertifiedEvilMatcher.lean`](Percolator/Verify/TypedCertifiedEvilMatcher.lean) | Direct-ABI conditional `ProgramMachine` refinement, attackMode reject, `Chain` commit | `StrictElfArtifact`, `AbiRuntimeObligations` (`Mono` correspondence, `RefinementConditions`, `RuntimeAdmissibility`, `InputRep`) |

[t22-1]: Percolator/Core/SimpleOps.lean#L21
  "SimpleOps.lean#L21 (handleInitDex)"

[t22-2]: Percolator/Verify/TypedSimpleWire.lean#L690
  "TypedSimpleWire.lean#L690 (initDex_pres)"

[t22-3]: Percolator/Verify/TypedSimpleSpecs.lean#L776
  "TypedSimpleSpecs.lean#L776 (handleInitDex_spec)"

[t22-4]: Percolator/Core/SimpleOps.lean#L68
  "SimpleOps.lean#L68 (handleCreateMarket)"

[t22-5]: Percolator/Verify/TypedSimpleWire.lean#L578
  "TypedSimpleWire.lean#L578 (createMarket_pres)"

[t22-6]: Percolator/Verify/TypedSimpleSpecs.lean#L886
  "TypedSimpleSpecs.lean#L886 (handleCreateMarket_spec)"

[t22-7]: Percolator/Core/SimpleOps.lean#L180
  "SimpleOps.lean#L180 (handleUpdateOracle)"

[t22-8]: Percolator/Verify/TypedSimpleWire.lean#L404
  "TypedSimpleWire.lean#L404 (updateOracle_pres)"

[t22-9]: Percolator/Verify/TypedSimpleSpecs.lean#L438
  "TypedSimpleSpecs.lean#L438 (handleUpdateOracle_spec)"

[t22-10]: Percolator/Core/SimpleOps.lean#L262
  "SimpleOps.lean#L262 (handleInitPortfolio)"

[t22-11]: Percolator/Verify/TypedSimpleWire.lean#L358
  "TypedSimpleWire.lean#L358 (initPortfolio_pres)"

[t22-12]: Percolator/Verify/TypedSimpleSpecs.lean#L205
  "TypedSimpleSpecs.lean#L205 (handleInitPortfolio_spec)"

[t22-13]: Percolator/Core/VaultOps.lean#L36
  "VaultOps.lean#L36 (handleDepositCollateral)"

[t22-14]: Percolator/Verify/TypedVaultWire.lean#L266
  "TypedVaultWire.lean#L266 (vaultOpsPres)"

[t22-15]: Percolator/Verify/TypedVaultSpecs.lean#L1214
  "TypedVaultSpecs.lean#L1214 (handleDepositCollateral_spec)"

[t22-16]: Percolator/Core/VaultOps.lean#L59
  "VaultOps.lean#L59 (handleWithdrawCollateral)"

[t22-17]: Percolator/Verify/TypedVaultWire.lean#L266
  "TypedVaultWire.lean#L266 (vaultOpsPres)"

[t22-18]: Percolator/Verify/TypedVaultSpecs.lean#L1319
  "TypedVaultSpecs.lean#L1319 (handleWithdrawCollateral_spec)"

[t22-19]: Percolator/Core/VaultOps.lean#L108
  "VaultOps.lean#L108 (handleDepositInsurance)"

[t22-20]: Percolator/Verify/TypedVaultWire.lean#L266
  "TypedVaultWire.lean#L266 (vaultOpsPres)"

[t22-21]: Percolator/Verify/TypedVaultSpecs.lean#L1098
  "TypedVaultSpecs.lean#L1098 (handleDepositInsurance_gen_noWrap)"

[t22-22]: Percolator/Core/VaultOps.lean#L140
  "VaultOps.lean#L140 (handleWithdrawInsurance)"

[t22-23]: Percolator/Verify/TypedVaultWire.lean#L266
  "TypedVaultWire.lean#L266 (vaultOpsPres)"

[t22-24]: Percolator/Verify/TypedVaultSpecs.lean#L1103
  "TypedVaultSpecs.lean#L1103 (handleWithdrawInsurance_gen)"

[t22-25]: Percolator/Core/SimpleOps.lean#L273
  "SimpleOps.lean#L273 (handleStartWindDown)"

[t22-26]: Percolator/Verify/TypedSimpleWire.lean#L348
  "TypedSimpleWire.lean#L348 (startWindDown_pres)"

[t22-27]: Percolator/Verify/TypedSimpleSpecs.lean#L138
  "TypedSimpleSpecs.lean#L138 (handleStartWindDown_spec)"

[t22-28]: Percolator/Core/SimpleOps.lean#L288
  "SimpleOps.lean#L288 (handleResolveMarket)"

[t22-29]: Percolator/Verify/TypedSimpleWire.lean#L558
  "TypedSimpleWire.lean#L558 (resolveMarket_pres)"

[t22-30]: Percolator/Verify/TypedSimpleSpecs.lean#L360
  "TypedSimpleSpecs.lean#L360 (handleResolveMarket_spec)"

[t22-31]: Percolator/Core/SimpleOps.lean#L315
  "SimpleOps.lean#L315 (handleCloseAccount)"

[t22-32]: Percolator/Verify/TypedSimpleWire.lean#L506
  "TypedSimpleWire.lean#L506 (closeAccount_pres)"

[t22-33]: Percolator/Verify/TypedSimpleSpecs.lean#L541
  "TypedSimpleSpecs.lean#L541 (handleCloseAccount_spec)"

[t22-34]: Percolator/Core/VaultOps.lean#L243
  "VaultOps.lean#L243 (handleClaimReward)"

[t22-35]: Percolator/Verify/TypedVaultWire.lean#L266
  "TypedVaultWire.lean#L266 (vaultOpsPres)"

[t22-36]: Percolator/Verify/TypedVaultSpecs.lean#L1128
  "TypedVaultSpecs.lean#L1128 (handleClaimReward_complete)"

[t22-37]: Percolator/Core/SimpleOps.lean#L354
  "SimpleOps.lean#L354 (handleSetPortfolioMatcher)"

[t22-38]: Percolator/Verify/TypedSimpleWire.lean#L371
  "TypedSimpleWire.lean#L371 (setPortfolioMatcher_pres)"

[t22-39]: Percolator/Verify/TypedSimpleSpecs.lean#L284
  "TypedSimpleSpecs.lean#L284 (handleSetPortfolioMatcher_spec)"

[t22-40]: Percolator/Core/VaultOps.lean#L175
  "VaultOps.lean#L175 (handleDepositBuffer)"

[t22-41]: Percolator/Verify/TypedVaultWire.lean#L266
  "TypedVaultWire.lean#L266 (vaultOpsPres)"

[t22-42]: Percolator/Verify/TypedVaultSpecs.lean#L1113
  "TypedVaultSpecs.lean#L1113 (handleDepositBuffer_gen)"

[t22-43]: Percolator/Core/VaultOps.lean#L208
  "VaultOps.lean#L208 (handleWithdrawBuffer)"

[t22-44]: Percolator/Verify/TypedVaultWire.lean#L266
  "TypedVaultWire.lean#L266 (vaultOpsPres)"

[t22-45]: Percolator/Verify/TypedVaultSpecs.lean#L1124
  "TypedVaultSpecs.lean#L1124 (handleWithdrawBuffer_gen)"
