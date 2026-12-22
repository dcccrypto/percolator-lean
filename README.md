# Percolator — Cross-margin perpetuals on Solana

**Research software. No independent production audit is claimed.** Provided under the [Apache License 2.0](LICENSE), “AS IS”, without warranty.

[Architecture](ARCHITECTURE.md) · [Proof catalog](PROOFS.md) · [Invariants](INVARIANTS.md) · [Build and test](#quickstart-build-test-and-verify)

`percolator-lean` is a margin and settlement engine written in Lean 4 and compiled to sBPF v3 with [`lean-svm`](https://github.com/aeyakovenko/lean-svm). One portfolio supports eight positions sharing free cash. Markets have separate price and funding rules, insurance, bankruptcy buffers, payout pots and rewards. Companion programs provide quoting, pooled liquidity, oracles, incentives and voting.

**Can I get my cash out?** On a classic SPL Token v1 exchange, if your Core portfolio has positive cash, no open positions, no required or locked margin, and no delegated matcher, other users cannot reduce your starting cash balance. You can withdraw all current cash with one signed transaction, including during an oracle outage. The genesis-based proof derives the backing sums rather than assuming them at withdrawal time. The destination must accept the collateral and have room for the payment. (Token-2022 KYC collateral with issuer freeze/delegate authority has separate freeze-aware coverage below.)

[Full cash withdrawal](Percolator/Verify/TypedGenesisFlatExit.lean#L95) · [Other-user histories](Percolator/Verify/TypedCoreOwnerScopedNi.lean#L135) · [Multiple exchanges](Percolator/Verify/AbstractMultiDexIsolation.lean#L255)

## Shared assumptions and deployment checks

The following four economic and availability assumptions are factored out of the user stories. Code cannot supply them:

- **Market risk & LVR.** Prices can move against you. Liquidity providers can lose money to better-informed traders even with correct prices. No theorem promises a profitable AMM or token value.
- **At least one honest keeper.** Someone must submit valid settlement and liquidation transactions in time and supply any capital and account resources required for a takeover. Permissionless access does not guarantee that anyone acts.
- **An honest, live oracle.** Price and funding clamps constrain updates; they cannot ensure accurate prices or delivery. The flat-cash exit above and the outage paths below state what remains available when delivery stops.
- **A willing, live counterparty.** Closing or trading on a live market needs someone willing to take the other side at acceptable terms and size. A reduce-only admission proof does not create liquidity.

**Deployment verification / upgrade-authority freeze is a separate operational check.** Verify the deployed bytes and program identities, then remove the loader upgrade authority for every relied-on program. An absent Core admin opcode alone does not freeze a Solana deployment. The [loader preservation theorem](Percolator/Verify/TypedMigrationBounty.lean#L447) preserves an already frozen installation with an assumed certified ELF binding. It does not perform deployment verification. **#105 wired the 12 conditional `TypedCertified*` composition leaves** ([`TypedCertifiedElfBridge`](Percolator/Verify/TypedCertifiedElfBridge.lean), covering 11 production targets plus `EvilMatcher`, alongside helper-call non-vacuity in [`TypedCertifiedElfNonVacuity`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean)); those leaves remain parameterized over concrete `StrictElfArtifact`, `SourceCorrespondence`, per-input `CursorScratchRuntimeObligations` (or direct-ABI `AbiRuntimeObligations` for `EvilMatcher`), and canonical stack relocation, which are tracked for discharge by **#169** and **`lean-svm#73`**.

**Common proof conditions.** Accounts must be valid, signatures authentic, and addresses and PDA seeds covered by the theorem's scope. In Core chain traces (`ProgramAgaveTrace`), [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L614) requires `VaultSeedScope` at every step: whenever `Core.dispatch` succeeds on an outflow opcode (`7, 9, 12, 21, 25`: `WithdrawCollateral`, `WithdrawInsurance`, `Liquidate`, `ClaimReward`, `WithdrawBuffer`), the slot-0 DEX key must lie in `w.vaultSeedDomain` for all PDA bumps. The runtime and token program must obey their modeled ownership, signing and transfer rules. Histories start at successful initialization or the stated valid balances. Transactions must reach a block; code does not control ordering or inclusion. An unrelated transaction must not also carry your authorization to spend unrelated funds.

[Account and signer model](Percolator/Verify/TypedChainComposition.lean#L312) · [Initialization](Percolator/Verify/TypedGenesisReachable.lean#L386) · [Address coverage](Percolator/Verify/AbstractMultiDexIsolation.lean#L113)

## Blast Radius: What Each Program Can (and Cannot) Break

These are **authority boundaries under the shared runtime assumptions**. A program cannot sign for another program's PDA or rewrite another program's accounts merely because they are supplied to it. The proofs below establish the modeled handler checks and account frames; they are not a theorem that arbitrary replacement bytecode still implements those checks. A Core failure can affect companion capital deposited in Core, and a pool failure can affect all users of that pool. Separate program IDs do not remove those dependencies.

For the three matchers, **bugs can only spend that AMM's own delegated LP funds**, through the Core interface, rather than acquiring custody of unrelated portfolios. A taker still authorizes its own trade and price limit. Losses on the delegated portfolio can have the ordinary settlement, insurance, buffer and ADL consequences described below; this is a custody boundary, not a promise that counterparties never experience market losses.

The build script defines **13 ELF targets: Core, ten companions and two test fixtures**. No compiled `.so` artifacts are checked into `scripts/` or `Percolator/` in this checkout; the inventory below was checked against [the build script](scripts/build-and-test.sh) and the available program sources. It is not a deployed-byte inspection.

### 1. Core — `percolator.so`

**Area of damage:** Core-owned DEX, market and portfolio state, and collateral held in its token vault, including AMM/user funds and companion deposits held inside Core.

**Worst case:** A Core bug could corrupt that accounting or lose those funds. Core does not thereby gain control of Incentives, Governance, or external programs' independent accounts, mints or pools. Vault and insurance capital placed inside Core remains exposed to Core.

**Proof boundary:** [Vault backing](Percolator/Verify/TypedComposition.lean#L97) and [Account totals from genesis](Percolator/Verify/TypedMarketSumsTrace.lean#L136) prove the implemented Core's accounting. [Foreign-program ownership isolation](Percolator/Verify/TypedCoreNoninterference.lean#L32) and [External execution frame](Percolator/Verify/TypedChainComposition.lean#L519) use runtime ownership and PDA signing to exclude unauthorized foreign writes and vault debits. Those runtime boundaries apply in the opposite direction for independently owned programs; the Core accounting proofs do not certify arbitrary faulty Core code.

### 2. Reference AMM — `matcher.so`

**Area of damage:** Its quote/configuration context and the LP portfolio that explicitly delegates to it; it has no token custody.

**Worst case:** Bad quotes can lose that AMM's own delegated LP funds or prevent fills. They cannot grant it another portfolio's withdrawal authority or bypass the taker's signed limit and Core's quote validation.

**Proof boundary:** [Pinned LP and authorities](Percolator/Verify/TypedMatcherSpecs.lean#L63) · [Delegation and taker authorization](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L625) · [CPI cannot write other accounts](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L408) · [Quantity and signed-price checks](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L29).

### 3. Oracle AMM — `oracle_amm_matcher.so`

**Area of damage:** Its AMM context, adaptive quote state and its own delegated LP/vault portfolio.

**Worst case:** A pricing bug can lose that AMM's delegated LP funds or stop its exits from finding fills. It cannot withdraw unrelated traders' funds, write the read-only feed/LP accounts during quoting, or spend another vault's capital. A failed risk estimate is not a guarantee against LVR.

**Proof boundary:** [Pinned portfolio](Percolator/Verify/TypedOracleAmmSpecs.lean#L174) · [Quote risk checks](Percolator/Verify/TypedOracleAmmSpecs.lean#L97) · [Only context writable during CPI](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L418) · [Core checks the delegation](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L625).

### 4. Personal order book — `limit_matcher.so`

**Area of damage:** Its order-book context and the owner's explicitly delegated LP portfolio.

**Worst case:** Buggy orders or triggers can lose that portfolio's delegated funds or fail to fill. Other users' portfolios and token accounts remain outside its spending authority.

**Proof boundary:** [Owner-signed orders](Percolator/Verify/TypedCompanionSuite.lean#L56) · [Trigger and price checks](Percolator/Verify/TypedCompanionSuite.lean#L148) · [Delegated portfolio authentication](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L625) · [Account-write isolation](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L408).

### 5. Oracle bridge — `oracle_adapter.so`

**Area of damage:** Its adapter state and the oracle updates it is authorized to submit for a bound Core market; it holds no trader cash.

**Worst case:** Incorrect or missing prices/funding can harm exposed positions or stall the market. **On nonempty markets, Core's birth-frozen price/funding clamps bound accepted updates, and this oracle authority cannot drain flat cash.** Empty markets (zero open interest and zero position basis) can snap price with zero funding, and repeated bounded updates can still cause large cumulative trading losses.

**Proof boundary:** [Core authority and price clamp](Percolator/Verify/TypedOracleAdapterSpecs.lean#L36) · [Combined price/funding budget and empty-market reset](Percolator/Verify/TypedCoreExactRules.lean#L490) · [Frozen limits](Percolator/Verify/TypedFrozenAndGenesis.lean#L150) · [Flat-cash protection and exit](Percolator/Verify/TypedGenesisFlatExit.lean#L95).

### 6. EWMA/terminal oracle — `ewma_oracle.so`

**Area of damage:** Its smoothing/terminal-resolution state and updates to the Core market that chose it.

**Worst case:** A faulty feed path can misprice exposed positions or stop updates. **On nonempty markets, accepted updates remain bounded by Core's birth-frozen price/funding clamps and cannot drain flat cash.** Empty markets can reset price with zero funding; terminal mode can stop future trading, and smoothing does not establish an honest price.

**Proof boundary:** [Pinned authorities](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L260) · [Terminal-state progression](Percolator/Verify/TypedEwmaAndOcoSpecs.lean#L280) · [Core clamps](Percolator/Verify/TypedCoreExactRules.lean#L490) · [Flat-cash exit](Percolator/Verify/TypedGenesisFlatExit.lean#L95).

### 7. Trading vault — `percolator_vault.so`

**Area of damage:** Its own pool state, LP receipts, fee-token account and PDA-owned Core portfolio.

**Worst case:** A bug in `percolator_vault.so` can lose or lock pooled capital across vaults governed by this program ID or misallocate their shares. Runtime ownership and PDA signing strictly isolate it from unrelated traders' Core portfolios, independent insurance pools, governance escrow and incentives mint authority; the implemented handler checks also bind each vault to its own PDA portfolio. Its own Core deposits also depend on Core.

**Proof boundary:** [Vault authority binding](Percolator/Verify/TypedCompanionSuite.lean#L723) · [Pinned AMM portfolio](Percolator/Verify/TypedVaultAmmRewards.lean#L358) · [Fee account has no delegate/close authority](Percolator/Verify/TypedVaultAmmRewards.lean#L370) · [Compiled share/pending ledger](Percolator/Verify/TypedShareLedgerVaultTrace.lean#L1380) · [Linked Core withdrawal](Percolator/Verify/TypedVaultCpiDischarge.lean#L937). These last two results retain their deployment/CPI and state premises.

### 8. Insurance and buffer pools — `insurance_module.so`

**Area of damage:** Its own pool/receipt state and the insurance or buffer balances for which each pool PDA is the market's designated authority.

**Worst case:** A bug in `insurance_module.so` can lose or lock capital across insurance/buffer pools governed by this program ID or misallocate their shares. Runtime ownership and PDA signing strictly isolate it from unrelated trading portfolios, vaults, governance escrow and incentives mint authority; the implemented handler checks also bind each pool to its own market authority. Core-held insurance and buffers also depend on Core. Fronting and bankruptcy can cause the specified pool losses without a module bug.

**Proof boundary:** [Pool binding](Percolator/Verify/TypedFrozenAndGenesis.lean#L230) · [Buffer authority binding](Percolator/Verify/TypedFrozenAndGenesis.lean#L241) · [Compiled share ledger](Percolator/Verify/TypedShareLedgerInsWithdraw.lean#L1214) · [Core/pool interleavings and loss accounting](Percolator/Verify/TypedCorePoolNavComplete.lean#L1396) · [Core insurance payment discharge](Percolator/Verify/TypedCoreCpiDischarge.lean#L3599).

### 9. Fee auction — `reward_module.so`

**Area of damage:** Its own configuration, auction epochs, bid receipts, quote pot and target-token escrow/sink, plus the bound market's accrued rewards.

**Worst case:** A bug can lose or lock auction funds or mispay bidders. Its authority is strictly isolated to its own pools/state; choosing it as reward recipient does not give it authority over collateral, insurance, buffers or unrelated markets' reward pots.

**Proof boundary:** [Bound reward authorities](Percolator/Verify/TypedRewardModuleSpecs.lean#L132) · [Auction budget](Percolator/Verify/TypedRewardModuleSpecs.lean#L39) · [Committed account-database trace invariant](Percolator/Verify/AbstractRewardAccountVerifiedTrace.lean#L169) · [Claim execution](Percolator/Verify/AbstractRewardAccountLiveness.lean#L114) · [Foreign Core state protection](Percolator/Verify/TypedChainComposition.lean#L519).

### 10. Emissions — `incentives_module.so`

**Area of damage:** Its own configuration, targets, epoch pools and checkpoints, and its PDA's authority to mint the designated incentive token. It reads external LP receipts without taking custody.

**Worst case:** A bug could misallocate incentives or damage its own issuance/state. It cannot spend Core collateral, vault shares, insurance capital or voting escrow. The implemented handlers enforce issuance caps; those caps are not a theorem about arbitrary replacement mint-authority code. Loss of incentive-token value can affect holders economically.

**Proof boundary:** [Token CPI restricted to capped minting](Percolator/Verify/TypedIncentivesSpecs.lean#L1347) · [Receipt authorization](Percolator/Verify/TypedIncentivesSpecs.lean#L1044) · [CPI-free governance application](Percolator/Verify/TypedIncentivesSpecs.lean#L797) · [Global epoch cap](Percolator/Verify/TypedIncentivesSpecs.lean#L2451). Authority over funds remains strictly isolated to its own state and designated mint.

### 11. Voting escrow — `governance_module.so`

**Area of damage:** Its own realm, proposals, vote records, escrow ledger and voting-token vault. Passed proposals can authorize the delayed incentive changes accepted by Incentives.

**Worst case:** A program bug can lose or lock its voting escrow or corrupt votes. A hostile majority can redirect future incentives within the implemented schedule. Governance cannot withdraw Core collateral, vault capital or insurance, and holds no incentive mint authority. Its custody is strictly isolated to its own pool/state.

**Proof boundary:** [All external-call classes](Percolator/Verify/TypedGovCpiDisjoint.lean#L42) · [No mint/treasury authority](Percolator/Verify/TypedGovernanceSpecs.lean#L1408) · [Owner-signed unlock](Percolator/Verify/TypedGovernanceSpecs.lean#L887) · [Open epochs protected](Percolator/Verify/TypedIncentivesSpecs.lean#L858). The escrow redemption arithmetic is separate from a complete compiled payment witness.

### 12. Adversarial test fixture — `evil_matcher.so`

**Area of damage:** Its test quote context and any test LP portfolio deliberately delegated to it. **Do not deploy it as a production matcher.**

**Worst case:** Deliberately invalid quotes fail, or a valid but bad quote loses its own delegated LP funds within Core's checks. It cannot write unrelated accounts through the matcher CPI or authorize a taker trade without the required signature.

**Proof boundary:** [Magic/status/sequence checks](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L23) · [Quantity/price checks](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L29) · [CPI account frame](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L418) · [Authentication](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L625). These are Core's defenses against any matcher, not a correctness proof of the malicious fixture.

### 13. No-operation test fixture — `noop.so`

**Area of damage:** No intended custody or protocol state; built from `Examples.Noop` in the pinned dependency for test/replay scenarios.

**Worst case:** It cannot supply a fresh valid matcher response merely by returning success. A different faulty program at this ID would still need delegated authority to spend funds; it cannot inherit another program's PDA. Do not use a test fixture as a live service.

**Proof boundary:** [Fresh response sequence required](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L23) · [Other accounts preserved](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L408) · [Foreign-program isolation](Percolator/Verify/TypedCoreNoninterference.lean#L32). These are interface/runtime bounds; this repository has no separate theorem certifying `noop.so`'s bytes.

## Trading and settlement

### 1. Is the exchange backed?

**Promise:** The token vault covers all five recorded exchange balances: collateral, insurance, payout pots, rewards and buffers. Portfolio and market sums agree with the corresponding DEX totals throughout covered histories from genesis.

**Limits:** Direct token transfers can create surplus. The market-account sum excludes payout pots. Backing is an accounting guarantee, not a guarantee that every winner can be paid immediately.

**Proofs:** [Vault backing](Percolator/Verify/TypedComposition.lean#L97) · [Portfolio sums](Percolator/Verify/TypedPortfolioSumsTrace.lean#L157) · [Combined sums (#100)](Percolator/Verify/TypedMarketSumsTrace.lean#L136) · [Individual portfolio bound](Percolator/Verify/TypedChainSums.lean#L157).

### 2. Who can trade or withdraw for me?

**Promise:** Withdrawing requires your signature. Direct trades require both owners' signatures. Matcher trades check the taker's signature and the LP's chosen delegation.

**Limits:** A delegated matcher can fill its authorized portfolio without another LP signature. Settlement, liquidation, ADL and wind-down have separate rules.

**Proofs:** [Withdrawal](Percolator/Verify/TypedVaultSpecs.lean#L1304) · [Direct trade](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L183) · [Matcher authorization](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L625) · [Account closure](Percolator/Verify/TypedSimpleSpecs.lean#L541).

### 3. Can the market maker change my terms?

**Promise:** Trading fees, margin rates, movement/funding limits and designated authorities stay fixed until the market is retired.

**Limits:** Settlement, liquidation, ADL and wind-down can still change a position. Check the oracle and fee recipient before trading.

**Proofs:** [Frozen market rules](Percolator/Verify/TypedFrozenAndGenesis.lean#L150) · [Frozen authorities](Percolator/Verify/TypedComposition.lean#L51).

### 4. What price can I be charged?

**Promise:** Proved direct opening trades enforce the spread band between initial and maintenance margin rates. Checked matcher quotes respect your nonzero signed price limit.

**Limits:** Zero sets no matcher price limit. A signed limit can allow a wider reducing close. End-to-end fee debits and every opening/reducing branch do not all share one proof.

**Proofs:** [Opening spread](Percolator/Verify/TypedCoreExactRules.lean#L1228) · [Signed fields](Percolator/Verify/TypedCoreExactRules.lean#L1079) · [Quote validation](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L29) · [Fee/margin calculation](Percolator/Verify/TypedCoreExactRules.lean#L1113).

### 5. How fast can prices and funding change?

**Promise:** Only the designated authority can update the mark. On a nonempty market, price movement and funding share one budget; funding also has rate and elapsed-time limits.

**Limits:** Consecutive slots halve movement limits above one basis point; a gap permits the full limit. An empty market with no remaining position basis can reset price with zero funding. Reduced positions can incur bounded rounding costs.

**Proofs:** [Oracle authority](Percolator/Verify/TypedOracleAdapterSpecs.lean#L36) · [Combined clamp and reset](Percolator/Verify/TypedCoreExactRules.lean#L490) · [Conditional rounding bound](Percolator/Verify/AbstractCensorshipBounds.lean#L275).

### 6. When can I be liquidated?

**Promise:** Liquidation requires a settlement shortfall or a position below maintenance after settlement. Other open positions must be refreshed in the current slot. The fee cannot exceed available cash plus the selected position's locked margin.

**Limits:** Constructive multi-leg liquidation requires coherent, synced portfolio accounting and the stated per-leg accounts, bounds, fees and funded keeper resources. It selects bankruptcy mode for positive bad debt and takeover mode otherwise.

**Proofs:** [Trigger and fee](Percolator/Verify/TypedCoreExactRules.lean#L668) · [Position freshness](Percolator/Verify/TypedTradeAndLiqSpecs.lean#L123) · [Multi-leg execution (#103)](Percolator/Verify/TypedLiqMultiLegComplete.lean#L643) · [Concrete instantiation](Percolator/Verify/TypedLiqMultiLegComplete.lean#L1177).

### 7. Can one market consume my other positions' margin?

**Promise:** Settling a loss consumes that position's unpaid profit, shared cash and its own locked margin, in that order. Other position records are preserved by that settlement.

**Limits:** All shared cash can be lost, leaving another position without a cushion. Separate portfolios separate cash budgets. The five-move bound is conditional arithmetic tied to compiled kernels, not a whole-chain “honest keeper implies zero bad debt” theorem.

**Proofs:** [Loss order](Percolator/Verify/TypedKernelSpecs.lean#L1406) · [Other positions](Percolator/Verify/TypedKernelSpecs.lean#L1223) · [Creation limits](Percolator/Verify/TypedMarketCreateRules.lean#L61) · [Five-move bound](Percolator/Verify/TypedAdlSafety.lean#L185).

### 8. When do I receive trading profits?

**Promise:** The live payout calculation pays the amount it processes in full or leaves it pending. Losing-trader payments and bankruptcy-buffer payments repay insurance advances before filling the payout pot.

**Limits:** Refreshing does not guarantee payment. Extreme gains can reach integer limits. After wind-down, a shortage can reduce unpaid claims using one fixed ratio with downward rounding. Whole-trace `MarketPnlSolvent` is not proved; the repository contains counterexamples to its unconditional form.

**Proofs:** [Live payout](Percolator/Verify/TypedKernelSpecs.lean#L977) · [Repayment order](Percolator/Verify/TypedKernelSpecs.lean#L325) · [Gain limits](Percolator/Verify/TypedKernelSpecs.lean#L1439) · [Resolution](Percolator/Verify/TypedSimpleSpecs.lean#L360) · [Claim rounding](Percolator/Verify/TypedSequentialShortfall.lean#L130).

### 9. Can my position be automatically reduced?

**Promise:** A successful bankruptcy liquidation requires positive shortfall. When the proved final step starts and ends active, the liquidated side is empty or satisfies the 1,000-to-1 reduction limit.

**Limits:** The opposite-side guarantee needs remaining position basis on the liquidated side. A tiny reduced position can still require margin while being too small to close by ordinary trading until wind-down or a size change.

**Proofs:** [Bankruptcy guard](Percolator/Verify/TypedLiqAdlExports.lean#L36) · [Reduction limits](Percolator/Verify/TypedLiqAdlExports.lean#L92) · [Close quantity](Percolator/Verify/TypedKernelSpecs.lean#L577) · [Active-market clearing condition](Percolator/Verify/TypedWindDownAndLiveness.lean#L569).

### 10. What happens if the oracle stops?

**Promise:** Anyone can start wind-down after the staleness limit. Covered sequences clear eligible positions, resolve the market and credit claims through the final claimant. Losing-leg and mixed-position sequences also have constructive proofs.

**Limits:** The complete sequences require their stated settlement, sibling-freshness, distinct-account, positive-claim and accounting conditions. The composed genesis-to-exit theorem [`winddown_composed_exit_from_genesis_book`](Percolator/Verify/AbstractWindDownGenesisFull.lean#L47) also takes an initial single-state [`BookMarginFits`](Percolator/Verify/AbstractWindDownDynProbe.lean#L49) premise (ensuring `u64` margin sums do not overflow on open portfolios holding legs on that market), rather than being unconditional across arbitrary 64-bit margin overflows. The final sweep needs both pool authorities (or falls back to the modeled dust routing). Multiple bankrupt siblings may require same-slot bankruptcy probes before clearing. Only the owner signs the final cash withdrawal.

**Proofs:** [Start wind-down](Percolator/Verify/TypedWindDownTrace.lean#L1359) · [Clear through final claim](Percolator/Verify/TypedWindDownMulti.lean#L452) · [Composed genesis wind-down exit](Percolator/Verify/AbstractWindDownGenesisFull.lean#L47) · [Mixed losing/solvent sequence (#102)](Percolator/Verify/TypedWindDownLosingComplete.lean#L413) · [Multiple bankruptcy probes](Percolator/Verify/TypedWindDownMulti.lean#L209) · [Two-market exit](Percolator/Verify/TypedMultiMarketOutageExit.lean#L847).

### 11. Can I withdraw my cash?

**Promise:** From a funded, flat portfolio with no required or locked margin and no matcher delegation, other users cannot lower your starting cash. One signed withdrawal returns all current cash to your specified token account.

**Limits:** Open positions require the relevant cash, margin and same-slot freshness checks. The open multi-leg witness covers its stated live-market conditions. The genesis-based flat theorem uses SPL Token v1; Token-2022 has separate coverage below.

**Proofs:** [Capital protection](Percolator/Verify/TypedCoreOwnerScopedNi.lean#L135) · [Full genesis-based exit (#100)](Percolator/Verify/TypedGenesisFlatExit.lean#L95) · [Covered multiple exchanges (#109)](Percolator/Verify/AbstractMultiDexIsolation.lean#L255) · [Stale-price withdrawal](Percolator/Verify/TypedGeneralLiveness.lean#L808) · [Open multi-leg withdrawal (#110)](Percolator/Verify/TypedWithdrawOpenMultiLeg.lean#L1132).

## Liquidity providers and rewards

### 12. What happens to my insurance deposit?

**Promise:** Insurance deposits buy shares against cash plus outstanding advances. Eligible exits burn shares and pay a rounded-down cash amount, subject to the request-time cap in delayed pools. Core insurance/buffer payment CPIs are constructively linked to the actual Core handler.

**Limits:** The first 1,000 shares remain locked; pre-existing value can add unallocated shares. Deposits stop during wind-down or excessive fronting. Set minimum shares to limit rounding loss. Exiting with advances outstanding forfeits your portion of those advances. Deposit cooldowns remain even with zero queue delay; delayed exits cap upside while retaining downside. Resolution can write off outstanding fronting.

**Proofs:** [Deposit floor](Percolator/Verify/TypedInsuranceSpecs.lean#L1069) · [Slippage bound](Percolator/Verify/AbstractInsSlippageAndNoSat.lean#L78) · [Payment formula](Percolator/Verify/TypedInsuranceSpecs.lean#L1412) · [Linked Core execution (#101)](Percolator/Verify/TypedCoreCpiDischarge.lean#L3599) · [Full payment witness](Percolator/Verify/TypedVaultCpiDischarge.lean#L1454) · [Loss-aware interleavings (#107)](Percolator/Verify/TypedCorePoolNavComplete.lean#L1396).

### 13. Can I share collateral across markets?

**Promise:** Eight position slots share free cash. Updating one position's margin preserves the other positions' locked margins.

**Limits:** Shared cash backs all positions. The separate cross-market history theorem assumes protected accounts remain non-writable during unrelated activity. The stronger flat-portfolio history theorem has its own scope.

**Proofs:** [Portfolio model](Percolator/Verify/TypedCoreNoninterference.lean#L13) · [Margin preservation](Percolator/Verify/TypedKernelInvPfl.lean#L29) · [Cross-market history](Percolator/Verify/TypedProofBAndD.lean#L112).

### 14a. What happens to bankruptcy buffer capital?

**Promise:** Bad debt charges the smaller of the shortfall and that market's available buffer. Pooled withdrawals have constructive payment and share-burn proofs.

**Limits:** Bad debt consumes buffer cash; an empty buffer can trigger wind-down. Pool shares do not prevent loss. Timing and Core transfer checks still apply.

**Proofs:** [Bad-debt charge](Percolator/Verify/TypedKernelSpecs.lean#L1038) · [Exact bankruptcy charge](Percolator/Verify/AbstractBufferShortfallKernels.lean#L255) · [21-opcode shortfall conservation](Percolator/Verify/AbstractBufferShortfall.lean#L227) · [Direct withdrawal](Percolator/Verify/TypedVaultSpecs.lean#L1109) · [Payment existence](Percolator/Verify/TypedInsWithdrawPayment.lean#L353) · [Share burn](Percolator/Verify/TypedCorePoolNavComplete.lean#L1455) · [Buffer loss accounting](Percolator/Verify/TypedCorePoolNavComplete.lean#L1396).

### 14b. Can I collect auction proceeds?

**Promise:** An eligible signed bid receipt in a settled auction can be closed, its rent refunded and its rounded quote payout paid. Covered committed traces preserve the auction's custody and receipt invariants.

**Limits:** Zero payout still closes the receipt. Claim execution requires the matching settled auction, enough recorded claims and available tokens. Burn and native-token sink paths have separate conditions.

**Proofs:** [Claim execution](Percolator/Verify/TypedRewardClaimTail.lean#L1151) · [Account-database histories (#106)](Percolator/Verify/AbstractRewardAccountVerifiedTrace.lean#L169) · [Claim liveness (#106)](Percolator/Verify/AbstractRewardAccountLiveness.lean#L114) · [Multiple-transaction witness](Percolator/Verify/AbstractRewardAccountDbWitness.lean#L138).

### 15a. Can I deposit into and withdraw from a trading vault?

**Promise:** Open-position deposits authenticate spot-aligned prices; the linked Core deposit preserves the proved share-price bounds. Automated new risk uses a 10% estimated margin cap; paying withdrawals leave initial margin at most 20% of remaining equity. Full flat and delayed open-leg payment witnesses now exist.

**Limits:** Half-equity headroom from a 10% state is shared among all LPs and assumes unchanged margin. Cash, losses, minimum locked shares, cooldowns, feed alignment and delayed caps still matter. A delayed witness paying one token from a particular open-leg fixture does not prove every vault can exit in every state.

**Proofs:** [Post-deposit NAV](Percolator/Verify/TypedVaultDepositNavPost.lean#L1482) · [Open deposit witness (#108)](Percolator/Verify/AbstractVaultDepositWitness.lean#L254) · [Entry cap](Percolator/Verify/TypedOracleAmmSpecs.lean#L97) · [Exit cap](Percolator/Verify/TypedCompanionSuite.lean#L948) · [Flat payment (#101)](Percolator/Verify/TypedVaultCpiDischarge.lean#L937) · [Withdrawal prices (#113)](Percolator/Verify/TypedVaultWithdrawSpotSafety.lean#L246) · [Delayed open-leg dispatcher payment (#114/#115)](Percolator/Verify/AbstractVaultOpenDelayedFinal.lean#L227).

### 15b. Can a market maker reduce inventory during an exit?

**Promise:** Once an automated exit unlocks, successful quotes must reduce inventory. Eligible reducing quotes fill the smallest of the request, per-fill maximum and opposing inventory. Off-mark reducing quotes and Core execution are linked under explicit admission conditions.

**Limits:** Price, feed, position, mode, quantity and the worse-priced side's margin checks must pass. A willing taker and actual settlement are still necessary. Wind-down markets have a separate path that can skip a dead feed.

**Proofs:** [Exit restriction](Percolator/Verify/TypedVaultAmmExit.lean#L271) · [Reducing quote](Percolator/Verify/TypedReduceOnlyForward.lean#L676) · [Off-mark Core composition (#104)](Percolator/Verify/TypedReduceOnlyOffMark.lean#L2655) · [Active/terminal feed witness (#114/#115)](Percolator/Verify/TypedVaultSpotAlignedSufficiency.lean#L676).

### 15c. Can someone reset my withdrawal queue or invent shares?

**Promise:** Covered insurance/vault dispatch histories preserve share ledgers, pending-share totals and the permanent dead-share contribution after bootstrap. Queue-changing owner operations require signatures, with one exception: once a vault withdrawal request has matured, anyone may settle it with vault Op 9 (#194), which burns the whole request and pays only a token account owned by the receipt owner.

**Limits:** The queue noninterference theorem protects a non-writable receipt and has its own permitted-other-activity arithmetic conditions. Ledger traces require the strict modeled CPI/deployment environment, including no successful self invocation. Neither result promises a fixed cash payout through trading losses. The vault dispatch-ledger trace covers opcodes 0 to 8. Op 9 steps are excluded from it and have handler-level proofs only, and a matured request can be settled at a time its owner did not choose.

**Proofs:** [Matured queue protection (#111)](Percolator/Verify/TypedWithdrawQueueNiAgave.lean#L235) · [Insurance dispatch ledger (#112)](Percolator/Verify/TypedShareLedgerInsWithdraw.lean#L1214) · [Vault dispatch ledger (#112)](Percolator/Verify/TypedShareLedgerVaultTrace.lean#L1380) · [Dead shares remain fixed](Percolator/Verify/TypedShareLedgerVaultTrace.lean#L1395).

## Incentives and voting

### 16. How many new tokens can be issued?

**Promise:** The birth-frozen base limit rises by at most the configured step each epoch until its ceiling. In the issuance model, claims across registered targets together fit each epoch's budget.

**Limits:** Existing supply is determined before initialization. Receipt submissions require owner signatures. The combined issuance theorem assumes valid registration and claim histories; it is not a universal Solana mint-supply trace theorem.

**Proofs:** [Schedule](Percolator/Verify/TypedIncentivesSpecs.lean#L1991) · [Receipt signature](Percolator/Verify/TypedIncentivesSpecs.lean#L1044) · [Individual claim](Percolator/Verify/TypedIncentivesSpecs.lean#L318) · [Combined issuance](Percolator/Verify/TypedIncentivesSpecs.lean#L2451) · [Cumulative bound](Percolator/Verify/TypedIncentivesSpecs.lean#L270).

### 17. Can governance redirect future incentives?

**Promise:** Governance can schedule future emission rates and target weights while preserving epochs still accepting receipts. Successful cancellation removes the matching vetoed change before activation. These actions do not replace existing program code or move users' positions.

**Limits:** A veto requires more than half the larger of snapshot/live supply and more than original support capped at supply minus one. Veto marking and pending cancellation have separate deadlines. A one-epoch delay can leave just one slot of notice; it does not guarantee time to unwind and withdraw.

**Proofs:** [Activation delay](Percolator/Verify/TypedIncentivesSpecs.lean#L797) · [Open epochs](Percolator/Verify/TypedIncentivesSpecs.lean#L858) · [Minimum notice](Percolator/Verify/TypedIncentivesNotice.lean#L77) · [Veto threshold](Percolator/Verify/TypedVetoComposition.lean#L13) · [Cancellation](Percolator/Verify/TypedVetoComposition.lean#L35) · [New target account frame](Percolator/Verify/TypedIncentivesSpecs.lean#L2020).

### 18. What happens to my voting tokens?

**Promise:** Voting preserves recorded principal and extends its lock through at least the end of voting. External calls are restricted to escrow transfers and vote-record setup.

**Limits:** Unlock requires your signature and an expired lock. Full redemption is proved in the escrow accounting model; a complete compiled governance withdrawal/SPL-payment witness remains open. There is no token-valuation guarantee.

**Proofs:** [Governance calls](Percolator/Verify/TypedGovCpiDisjoint.lean#L42) · [Voting](Percolator/Verify/TypedGovernanceSpecs.lean#L828) · [Unlock checks](Percolator/Verify/TypedGovernanceSpecs.lean#L887) · [Full ledger redemption](Percolator/Verify/TypedMigrationBounty.lean#L530).

## Token-2022 KYC stablecoin collateral

Core and the supported companion paths accept the covered Token-2022 KYC stablecoin configuration, including an issuer freeze authority, `DefaultAccountState::Frozen`, `PermanentDelegate` and `MetadataPointer`. This is collateral coverage, separate from RewardModule's policy for auction target tokens. Fee-on-transfer collateral is rejected; the accounting relies on exact transfer amounts.

**Issuer powers remain real.** `allowFreeze = 1` opts into issuer-controlled freezing. Newly created frozen token accounts need issuer thawing before transfers can succeed. A permanent delegate can seize or burn tokens independently of ordinary account delegation. The Token-2022 external-trace theorem explicitly excludes issuer debits while allowing authorized freeze/thaw; it proves backing in that scope, **not withdrawal liveness while frozen or protection from issuer seizure**. Do not read the flat SPL Token v1 exit theorem as a universal KYC-token exit guarantee.

- [TypedToken2022Guard: transfer syscall guards](Percolator/Verify/TypedToken2022Guard.lean#L118) and [Vault initialization guard](Percolator/Verify/TypedToken2022Guard.lean#L347) link the covered Token-2022 syscalls to their required guards.
- [AbstractToken2022VaultOps: exact collateral deposit](Percolator/Verify/AbstractToken2022VaultOps.lean#L17), [exact collateral withdrawal](Percolator/Verify/AbstractToken2022VaultOps.lean#L166) and [AbstractToken2022OpLiqFee: exact liquidation fee](Percolator/Verify/AbstractToken2022OpLiqFee.lean#L215) cover the Core operations under their stated CPI/account premises.
- [TypedToken2022Vault: committed transfer](Percolator/Verify/TypedToken2022Vault.lean#L2133) and [PDA-signed committed transfer](Percolator/Verify/TypedToken2022Vault.lean#L2156) connect token effects to account bytes.
- [AbstractToken2022Chain: Core preservation](Percolator/Verify/AbstractToken2022Chain.lean#L44), [scoped history preservation](Percolator/Verify/AbstractToken2022Chain.lean#L199) and [issuer-scope boundary](Percolator/Verify/AbstractToken2022Scope.lean#L56) state the chain guarantees. [Genesis/thaw/Core witness](Percolator/Verify/AbstractToken2022Witness.lean#L211) supplies non-vacuity evidence.
- [boring_93_token2022_kyc_stable_collateral](svm-runner/src/boring_tests.rs#L20099) exercises the real KYC configuration across Core, Vault, Insurance, Reward and AMM paths in LiteSVM; [the scenario](svm-runner/src/boring_tests.rs#L19063) includes rejection of transfer-fee collateral. A test is execution evidence, not a Lean theorem.

## Certification & TCB Boundary

The table and boundary list below separate what the Lean kernel checks today from what remains parameterized or outside the formal model.

- **Proved today:**
  - **Executable Lean handler properties:** `SolanaM` / `SvmState` specs, pure models, and companion specs across Core and companions.
  - **Core chain conservation & authorization:** 5-bucket conservation (`C + I + R + F + B = V <= SPL`) and `unauthorisedOut = 0` under modeled `TypedWorld` and [`VaultScopedTrace`](Percolator/Verify/TypedChainComposition.lean#L614) (outflow opcodes `7, 9, 12, 21, 25`).
  - **`WaveHandlers` construction:** [`TypedComposition.waveHandlers`](Percolator/Verify/TypedComposition.lean#L44) discharges all 21 live Core `HandlerPres` obligations under `VaultSeedScope`.
  - **Static strict compilation & reproducible ELFs:** [`scripts/build-and-test.sh`](scripts/build-and-test.sh) builds all 13 `--certify` ELFs (12 `TypedCertified*` targets + `noop.so` from `Examples.Noop`) with deterministic sizes and FIPS 180-4 SHA-256 digests (`expectedElfSize` / `expectedSha256Hex`).
  - **Helper-call runtime non-vacuity:** [`helperCall_serializeTxWithCpiSp_satisfiable`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean#L128) proves `validateMachineProgram = true`, `InputRep`, and `RuntimeAdmissibility` are jointly satisfiable on a small `depth = 1` IR program with `initSp = STACK_MEM_LO + 4096`.
  - **Conditional symbolic `ProgramMachine` refinement:** [`TypedCertifiedElfBridge`](Percolator/Verify/TypedCertifiedElfBridge.lean) and the 12 `TypedCertified*` leaves lift `SolanaM` outcomes and `Chain` commits to `ProgramMachine` execution conditional on `(art, obs)`.
- **Currently parameterized / assumed (tracked by `#169` & `lean-svm#73`, and `#171`):**
  - Concrete `StrictElfArtifact` instantiation (`art : StrictElfArtifact env entry opts expectedElfSize expectedSha256Hex`) for each of the 12 targets.
  - `SourceCorrespondence` linking each Lean entrypoint/dispatch to its `Mono` IR.
  - Per-input `CursorScratchRuntimeObligations` for the 11 cursor-scratch targets (and direct-ABI `AbiRuntimeObligations` for `EvilMatcher`).
  - Canonical stack relocation (`StackSpAccAgreement` bridging `STACK_MEM_HI` `serializeTxWithCpi` to relocated `initSp` `serializeTxWithCpiSp`).
  - `VaultScopedTrace` seed-domain coverage (`VaultSeedScope`) on every successful outflow step (`7, 9, 12, 21, 25`).
  - Initial wind-down [`BookMarginFits`](Percolator/Verify/AbstractWindDownDynProbe.lean#L49) premise on [`winddown_composed_exit_from_genesis_book`](Percolator/Verify/AbstractWindDownGenesisFull.lean#L47).
  - Agave loader / interpreter / JIT external execution TCB outside `ProgramMachine` and `TypedWorld`.
  - Operational deployment facts (on-chain ELF byte verification, loader upgrade-authority freeze/burn, quote-mint freeze / Token-2022 policy).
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

*(Note: `noop.so` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh) is compiled with `--certify` from `Examples.Noop` in the pinned dependency and has no `TypedCertified*` leaf in this repository.)*

## Proof coverage and remaining work

Links above point to declarations in this checkout. “Compiled” means the Lean program's execution under the modeled runtime, not automatic certification of a deployed ELF. A constructive witness proves successful execution from its explicit conditions; a concrete fixture proves that particular case. Arithmetic/ledger models and conditional account frames have narrower scopes than whole-chain execution.

The newly closed user-story obligations #100–#104, #106, #108, #112 and #114/#115 are linked below with their remaining conditions. Deployment freeze remains an operational check; #105 wired the 12 conditional `TypedCertified*` leaves, and #169 tracks discharging their `art` / `obs` premises.

| Work item | Verified result and practical boundary |
|---|---|
| #100 | [Genesis accounting sums](Percolator/Verify/TypedMarketSumsTrace.lean#L136) and [full flat exit](Percolator/Verify/TypedGenesisFlatExit.lean#L95) remove the old endpoint-sums gap for covered histories. |
| #101 | [Insurance Core discharge](Percolator/Verify/TypedCoreCpiDischarge.lean#L3599), [vault/Core composition](Percolator/Verify/TypedVaultCpiDischarge.lean#L937) and [payment witness](Percolator/Verify/TypedVaultCpiDischarge.lean#L1472) retain concrete wire, balance and deployment conditions. |
| #102 | [Mixed wind-down exit](Percolator/Verify/TypedWindDownLosingComplete.lean#L413) and [all-claimant sequence](Percolator/Verify/TypedWindDownMulti.lean#L452) cover their specified settlement/claim states. |
| #103 | [Multi-leg liquidation completeness](Percolator/Verify/TypedLiqMultiLegComplete.lean#L643) requires synced coherent portfolios and supplied per-leg resources. |
| #104 | [Off-mark matcher/Core reducing execution](Percolator/Verify/TypedReduceOnlyOffMark.lean#L2655) retains explicit price, inventory and paying-side admission conditions. |
| #105 | **Wired (conditional):** [`TypedCertifiedElfBridge`](Percolator/Verify/TypedCertifiedElfBridge.lean), 12 conditional `TypedCertified*` `ProgramMachine` refinement leaves, and [`TypedCertifiedElfNonVacuity`](Percolator/Verify/TypedCertifiedElfNonVacuity.lean). Discharging concrete `StrictElfArtifact` (`art`) and per-input `CursorScratchRuntimeObligations` / `AbiRuntimeObligations` (`obs`) is tracked by **#169** and **`lean-svm#73`**. |
| #106 | [Reward account-database trace](Percolator/Verify/AbstractRewardAccountVerifiedTrace.lean#L169), [SPL-burn settlement liveness](Percolator/Verify/AbstractRewardAccountLiveness.lean#L51), [wSOL-sink settlement liveness](Percolator/Verify/AbstractRewardAccountLiveness.lean#L81), [claim liveness](Percolator/Verify/AbstractRewardAccountLiveness.lean#L114) and [multi-transaction witness](Percolator/Verify/AbstractRewardAccountDbWitness.lean#L138) cover the modeled auction environment. |
| #107 | [All-live-op insurance/buffer laws](Percolator/Verify/TypedCoreLiveOpsDischarge.lean#L2842) and [pool interleavings](Percolator/Verify/TypedCorePoolNavComplete.lean#L1396) account for real buffer losses and fronting write-offs. |
| #108 | [Final deposit NAV](Percolator/Verify/TypedVaultDepositNavPost.lean#L1482) and [open-position witness](Percolator/Verify/AbstractVaultDepositWitness.lean#L254) connect Core credit to share-price bounds. |
| #109 | [Multi-DEX flat exit](Percolator/Verify/AbstractMultiDexIsolation.lean#L255) retains the covered DEX set and seed-domain assumptions. |
| #110 | [Live multi-leg cash withdrawal](Percolator/Verify/TypedWithdrawOpenMultiLeg.lean#L1132) requires freshness, solvency and token-account conditions. |
| #111 | [Matured queue protection](Percolator/Verify/TypedWithdrawQueueNiAgave.lean#L235) requires receipt non-writability and permitted other-activity premises. |
| #112 | [Insurance ledger](Percolator/Verify/TypedShareLedgerInsWithdraw.lean#L1214) and [vault ledger](Percolator/Verify/TypedShareLedgerVaultTrace.lean#L1380) cover compiled traces in their strict CPI/deployment environment. |
| #113 | [Withdrawal price authentication](Percolator/Verify/TypedVaultWithdrawSpotSafety.lean#L246) and [diverged-price rejection](Percolator/Verify/TypedVaultWithdrawSpotSafety.lean#L609) establish the stated guard behavior. |
| #114 / #115 | [Delayed request/dispatch composition](Percolator/Verify/AbstractVaultOpenCompose.lean#L155), [full open-leg payment fixture](Percolator/Verify/AbstractVaultOpenDelayedFinal.lean#L227) and [mixed live/terminal alignment](Percolator/Verify/TypedVaultSpotAlignedSufficiency.lean#L676) retain feed, timer, cash and exit-gate conditions. |
| #168 | [Multi-leg fronted winner partial withdrawal (long 3-tx Op 23→Op 10→Op 7)](Percolator/Verify/AbstractWinnerFrontedMultiLegChain.lean#L29), [direct Op 23→Op 7 chain (both sides)](Percolator/Verify/AbstractWinnerFrontedDirectChain.lean#L186), [2-leg long-taker witness](Percolator/Verify/AbstractWinnerFrontedMultiLegWitness.lean#L173) and [2-leg short-taker witness](Percolator/Verify/AbstractWinnerFrontedShortWitness.lean#L173) generalize #162 to open sibling legs, both taker directions, and arbitrary partial withdrawals passing the remaining-legs IM gate. |
| #194 | Vault Op 9 `SettleMaturedWithdrawVault`: [payout pinned to the request owner](Percolator/Verify/AbstractVaultDustSettleGuard.lean#L41), [maturity, whole-request pending-share decrement and exit gate](Percolator/Verify/AbstractVaultDustSettleAccounting.lean#L71), [concrete dust-settle then Op 8 reopen](Percolator/Verify/AbstractVaultDustSettleWitness.lean#L156) and the unchanged [#189 guard](Percolator/Verify/AbstractVaultDustSettleWitness.lean#L202). The compiled share-ledger and same-slot pool trace theorems exclude Op 9 steps (see the [proof catalog](PROOFS.md#8-known-gaps-and-counterexamples-so-they-are-not-relied-on)). |

Remaining boundaries include deployed-byte identity/freeze checks, complete compiled governance escrow payment, the unconditional whole-trace PnL-solvency claim, general unwind/exit progress without supplied liquidity, and chain-wide no-saturation guarantees without raw-basis and keeper-rate hypotheses. The proof catalog's historical counts and gap descriptions may lag the newer declaration links above.

The trusted components include the Lean kernel, the pinned `lean-svm` execution/runtime model, account/signature/PDA assumptions and the covered token semantics. Lowering, assembly, emitted ELF validation and their validators retain the trust boundaries described in the [proof catalog](PROOFS.md#7-trusted-computing-base). `--certify` runs compiler certification checks during build; discharging the concrete `StrictElfArtifact` (`art`) and per-input `obs` premises in the 12 `#105` leaves is tracked by `#169` and `lean-svm#73`, and on-chain deployment verification remains an operational check. The namespace hygiene audit is a syntactic heuristic, not a semantic proof of non-vacuity.

## Quickstart: build, test and verify

Use the Lean toolchain in [lean-toolchain](lean-toolchain) and Rust/Cargo for [svm-runner](svm-runner). Lake pins **`lean-svm` revision `24dcb4613872e17d7a796bc093d31999d5f03157`** in [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json). Run commands from the repository root.

```bash
# Build proofs and run the namespace hygiene audit.
lake build Percolator.Verify.TypedHygieneCheck

# Build the pinned compiler, request certification for all 13 ELF targets,
# then run the 17 LiteSVM suites and standalone Rust release tests.
./scripts/build-and-test.sh

# Run the standalone release tests again against the built ELF artifacts.
cargo test --manifest-path svm-runner/Cargo.toml --release

# Run the KYC collateral scenario after building the required ELFs.
cargo test --manifest-path svm-runner/Cargo.toml --release boring_93_token2022_kyc_stable_collateral

# Inspect local artifact digests; this does not prove ELF refinement.
sha256sum build/*.so

# Check documentation anchors, declaration labels, wording and compiler pins.
python3 -B scripts/check_docs.py
```

The build script's LiteSVM runner invocation is:

```bash
cargo run --manifest-path svm-runner/Cargo.toml --release -- \
  build/percolator.so build/matcher.so build/oracle_adapter.so \
  build/reward_module.so build/evil_matcher.so build/percolator_vault.so \
  build/limit_matcher.so build/oracle_amm_matcher.so build/ewma_oracle.so \
  build/insurance_module.so
```

A documentation check does not execute Lean builds, compiler certification or LiteSVM tests. Build/certification failures must be resolved before claiming a fresh successful verification run. See [ARCHITECTURE.md](ARCHITECTURE.md) for the wire layouts, instruction reference and further build details.
