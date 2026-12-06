/-
  Percolator.Verify.Composition
  Mainnet-Beta Headline Instantiation of All 13 Plain-English User Product-Action Promises
  (P1–P12), W1 (`SanitizedTx`), W2 (`CpiPolicyAgave`), W3 (`AgaveExternalIxStep`),
  W4 (Frozen `LoaderLinkedTrace`), Prizes 1–3 Bounty Corollary, & 0-Hypothesis Non-Vacuity Witnesses:

  Instantiates `Percolator.Verify.Promises` with:
    - `HandlerFrames.dispatch_chainStepSummary` (all 21 live opcodes + dead opcodes on compiled
      `Percolator.Program.dispatch` under W2 `CpiPolicyAgave`),
    - `MainnetFacts.mainnetDeploymentFacts` (0-hypothesis kernel-decided SHA-256 / Ed25519 PDA
      derivations via `LeanSVM.Verify.CryptoPda`),
    - `MainnetFacts.mainnetPercolatorTCB hUnique` (ONLY 1 cryptographic hypothesis: bounded ≤ 512 B
      SHA-256 second-preimage resistance for `DexVault` PDA).

  Pure Lean 4 kernel: `[propext, Classical.choice, Quot.sound]` ONLY —
  0 `sorry`, 0 `bv_decide`, 0 `native_decide`, 0 heartbeat bumps, 0 warnings,
  0 unconstrained existentials, 0 `UserSecurity.*` references.
-/
import Percolator.Verify.HandlerFrames
import Percolator.Verify.Promises
import Percolator.Verify.MainnetFacts

namespace Percolator.Verify.Composition

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify
open LeanSVM.Input
open Percolator
open Percolator.Verify
open Percolator.Verify.Spec
open Percolator.Verify.Promises
open Percolator.Verify.MainnetFacts

/-! ===========================================================================
    SECTION 1: MAINNET DISPATCH & INBOUND-PDA DISCHARGE
    =========================================================================== -/

/-- Shorthand for the single irreducible cryptographic hypothesis (`≤ 512 B` SHA-256
    second-preimage resistance for the Mainnet-Beta `DexVault` PDA). -/
abbrev MainnetVaultUnique : Prop :=
  PdaTargetSeedUnique MAINNET_VAULT_PDA
    (pda3SeedsBytes TAG_DEX_VAULT MAINNET_DEX MAINNET_VAULT_BUMP)
    (pubkeyToBytes MAINNET_PERCOLATOR_PROG)

/-- Master Mainnet-Beta dispatch soundness (`PercolatorDispatchStepSummary`) across all 21 live
    opcodes + dead opcodes + arbitrary W2 `CpiPolicyAgave` external matchers on Op 23. -/
theorem mainnet_dispatch_summary (hUnique : MainnetVaultUnique) :
    PercolatorDispatchStepSummary mainnetDeploymentFacts (mainnetPercolatorTCB hUnique) :=
  HandlerFrames.dispatch_chainStepSummary mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)

/-- Kernel-decided separation between the 4 authorized inbound CPI PDAs and `MAINNET_VAULT_PDA`
    (ZERO hypotheses). -/
theorem mainnet_inboundPdas_avoid_vault :
    InboundPdasAvoidVault mainnetDeploymentFacts mainnetAllowedInboundPdas :=
  mainnetAllowedInboundPdas_ne_vault

/-- Any non-signing on-curve user satisfies `UserNeverSigns` whenever `¬ allowedSigners u`. -/
theorem mainnet_onCurve_userNeverSigns
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop} {u : Pubkey}
    (hNoSig : ¬ allowedSigners u) (hOnCurve : ¬ ConcreteIsOffCurvePda u) :
    UserNeverSigns (df := mainnetDeploymentFacts)
      (mainnetPercolatorTCB hUnique) allowedSigners mainnetAllowedInboundPdas u :=
  ⟨hNoSig, Or.inl hOnCurve⟩

/-- Concrete Mainnet-Beta `MAINNET_BOUNTY_OWNER` (`A3Mu…`) never signs when excluded from
    `allowedSigners` (ZERO extra curve hypotheses — discharged by `mainnetBountyOwner_onCurve`). -/
theorem mainnet_bountyOwner_neverSigns
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    (hNoSig : ¬ allowedSigners MAINNET_BOUNTY_OWNER) :
    UserNeverSigns (df := mainnetDeploymentFacts)
      (mainnetPercolatorTCB hUnique) allowedSigners mainnetAllowedInboundPdas
      MAINNET_BOUNTY_OWNER :=
  mainnet_onCurve_userNeverSigns hUnique hNoSig mainnetBountyOwner_onCurve

/-! ===========================================================================
    SECTION 2: ALL 13 PLAIN-ENGLISH USER PRODUCT-ACTION PROMISES ON MAINNET-BETA
    =========================================================================== -/

/-- **MAINNET PROMISE 1 — Deposit & Vault Custody**:
    Across ANY Agave trace on Mainnet-Beta, global 4-bucket vault solvency (`C+I+R+F = V ≤ T_actual`)
    holds at every reachable state, and any idle non-signing user's balance can never shrink. -/
theorem mainnet_deposit_credited_and_vault_solvent
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop} {c0 cN : Chain}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0) :
    ChainDexConserved mainnetDeploymentFacts cN ∧
    (∀ (u pKey : Pubkey) (a0 : ChainAcct),
      UserNeverSigns (df := mainnetDeploymentFacts)
        (mainnetPercolatorTCB hUnique) allowedSigners mainnetAllowedInboundPdas u →
      c0.accts pKey = some a0 →
      isLivePflAcct MAINNET_PERCOLATOR_PROG a0 →
      acctPflDex a0 = MAINNET_DEX →
      acctPflOwner a0 = u →
      acctPflMatcherCtx a0 = Pubkey.zero →
      (∀ i < MAX_LEGS.toNat, acctLegActive a0 i = 0) →
      ∃ aN, cN.accts pKey = some aN ∧ isLivePflAcct MAINNET_PERCOLATOR_PROG aN ∧
        acctPflOwner aN = u ∧ acctPflDex aN = MAINNET_DEX ∧
        acctPflMatcherCtx aN = Pubkey.zero ∧
        (acctPflCapital a0).toNat ≤ (acctPflCapital aN).toNat ∧
        (∀ i < MAX_LEGS.toNat, acctLegActive aN i = 0)) :=
  deposit_credited_and_vault_solvent
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault hTr hInv0

/-- **MAINNET PROMISE 2 — Withdraw Above IM in One Transaction**:
    Constructive `SanitizedTx` 1-tx withdrawal whenever `totCap - amount ≥ totalIm` with fresh
    oracles, paired with compiled `handleWithdrawCollateral` signer & account pinning. -/
theorem mainnet_withdraw_above_im_in_one_tx
    {verifySig : Ed25519Verifier} {msgBytes sig : ByteArray}
    {c : Chain} {pKey u destTokKey : Pubkey} {trailMktKeys : List Pubkey} {amount : UInt64}
    {dexAcct pflAcct destTok mintAcct vaultTok : ChainAcct}
    (hReady : Liveness.ChainWithdrawReady c MAINNET_PERCOLATOR_PROG MAINNET_DEX pKey u destTokKey
                MAINNET_USDC_MINT MAINNET_VAULT_PDA trailMktKeys amount
                dexAcct pflAcct destTok mintAcct vaultTok)
    (hProgFresh : MAINNET_PERCOLATOR_PROG ∉
      (MAINNET_DEX :: pKey :: u :: destTokKey :: MAINNET_USDC_MINT :: MAINNET_VAULT_PDA ::
        splTokenProgId :: trailMktKeys))
    (hSig : verifySig u msgBytes sig) :
    (∃ (msg : SolanaMessage) (cix : CompiledIx),
      SanitizedTx verifySig msgBytes c msg [sig] ∧
      msg.instructions = [cix] ∧
      msgSigners msg = [u] ∧
      ixProgramId msg cix = MAINNET_PERCOLATOR_PROG ∧
      toTxAccMetas msg cix =
        Liveness.withdrawMetas MAINNET_DEX pKey u destTokKey MAINNET_USDC_MINT MAINNET_VAULT_PDA trailMktKeys ∧
      cix.data = Liveness.withdrawIx amount ∧
      (∃ sPost, Program.dispatch ACC_MEM_LO
        (serializeTx c (toTxAccMetas msg cix) (msgSigners msg) cix.data (ixProgramId msg cix)) = .ok () sPost) ∧
      let c' := executeChainTxn c (ixProgramId msg cix) Program.dispatch
                  (toTxAccMetas msg cix) (msgSigners msg) cix.data
      Liveness.chainPflCapital c' pKey = Liveness.chainPflCapital c pKey - amount ∧
      (∃ destA', c'.accts destTokKey = some destA' ∧ destA'.splAmount = destTok.splAmount + amount) ∧
      (∃ vaultA', c'.accts MAINNET_VAULT_PDA = some vaultA' ∧
        vaultA'.splAmount = vaultTok.splAmount - amount)) ∧
    (∀ (input : Ptr) (s s' : SvmState),
      Program.handleWithdrawCollateral input s = .ok () s' →
      ∃ (dex pfl owner destTokA mint vaultPda tokProg : AccountView)
        (ix : LeanSVM.ByteSlice) (pId : Ptr) (amt : UInt64),
        parseStrict7 input PErr.aliasedAccounts s =
          .ok (dex, pfl, owner, destTokA, mint, vaultPda, tokProg, ix, pId) s ∧
        s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
        accKey s owner = readPubkey s (AccountView.dataPtr pfl + PflOff.owner) ∧
        accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
        accKey s tokProg = splTokenProgId ∧
        accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
        accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
        accKey s destTokA ≠ accKey s vaultPda ∧
        amt = s.readU64 (ix.ptr + 1) ∧
        0 < amt.toNat) :=
  withdraw_above_im_in_one_tx hReady hProgFresh hSig

/-- **MAINNET PROMISE 3 — Trade & Portfolio Authority**:
    Without user `u`'s signature, nobody can withdraw, place signed trades, close `u`'s portfolio,
    or change `owner`/`dex`/`matcherCtx`; every step in `u`'s `BoundedLedgerChain` satisfies
    `NonSignerStepAllowed`. -/
theorem mainnet_only_you_or_your_opted_in_matcher_can_trade
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {u pKey : Pubkey} {a0 : ChainAcct}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hU : UserNeverSigns (df := mainnetDeploymentFacts)
            (mainnetPercolatorTCB hUnique) allowedSigners mainnetAllowedInboundPdas u)
    (h0 : c0.accts pKey = some a0) (hLive0 : isLivePflAcct MAINNET_PERCOLATOR_PROG a0)
    (hDex0 : acctPflDex a0 = MAINNET_DEX) (hOwn0 : acctPflOwner a0 = u) :
    (∃ aN, cN.accts pKey = some aN ∧ isLivePflAcct MAINNET_PERCOLATOR_PROG aN ∧
      acctPflOwner aN = u ∧ acctPflDex aN = MAINNET_DEX ∧
      acctPflMatcherCtx aN = acctPflMatcherCtx a0) ∧
    (∃ entries, BoundedLedgerChain mainnetDeploymentFacts u pKey c0 cN entries ∧
      ∀ e ∈ entries, NonSignerStepAllowed mainnetDeploymentFacts pKey e) :=
  only_you_or_your_opted_in_matcher_can_trade
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault hTr hU h0 hLive0 hDex0 hOwn0

/-- **MAINNET PROMISE 4 — Trade Fees & Funding Bounded**:
    Birth-frozen fee/funding/recipient parameters, 100% of trade fees routed to `Market.rewardAccrued`
    & `Dex.totalRewards` ($0 to insurance, $0 to DEX admin), and compiled `checkFundingCfg` +
    `computeBuiltInFunding` bounds. -/
theorem mainnet_trade_fee_and_funding_bounded
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {mKey : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (h0 : c0.accts mKey = some a0) (hLive0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG a0)
    (hN : cN.accts mKey = some aN) (hLiveN : isLiveMktAcct MAINNET_PERCOLATOR_PROG aN) :
    (acctMktTradeFeeBps aN = acctMktTradeFeeBps a0 ∧
     acctMktFundingCfg aN = acctMktFundingCfg a0 ∧
     acctMktRewardRecipient aN = acctMktRewardRecipient a0) ∧
    (∀ (dData mData totalFee : UInt64) (s s' : SvmState),
      dData.toNat + DexOff.size.toNat ≤ 2 ^ 64 →
      mData.toNat + MktOff.size.toNat ≤ 2 ^ 64 →
      (dData.toNat + DexOff.size.toNat ≤ mData.toNat ∨ mData.toNat + MktOff.size.toNat ≤ dData.toNat) →
      Program.creditTradeFee dData mData totalFee s = .ok () s' →
      s'.readU64 (mData + MktOff.insurance) = s.readU64 (mData + MktOff.insurance) ∧
      (s'.readU64 (mData + MktOff.rewardAccrued)).toNat =
        (s.readU64 (mData + MktOff.rewardAccrued)).toNat + totalFee.toNat ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat +
        (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat +
        (s'.readU64 (dData + DexOff.totalRewards)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat +
        (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat +
        (s.readU64 (dData + DexOff.totalRewards)).toNat) ∧
    (∀ (fundingCfg tradeFeeBps maxMoveBps : UInt64) (s s' : SvmState),
      Program.checkFundingCfg fundingCfg tradeFeeBps maxMoveBps s = .ok () s' →
      s' = s ∧
      (fundingCfg ≠ 0 →
        let maxFundBps := ((fundingCfg >>> 32) &&& 0xFFFF).toNat
        let decaySlots := ((fundingCfg >>> 48) &&& 0xFFFF).toNat
        let feeBudget  := tradeFeeBps.toNat * SLOTS_PER_8H.toNat
        0 < tradeFeeBps.toNat ∧
        maxFundBps ≤ MAX_FUND_8H_BPS.toNat ∧
        maxFundBps * decaySlots ≤ feeBudget ∧
        maxMoveBps.toNat * decaySlots ≤ feeBudget)) ∧
    (∀ (fundingCfg premBiased oldPrice remBudget dt : UInt64)
       (fSign : UInt8) (fundE6 nextPrem : UInt64) (s s' : SvmState),
      KernelSpecs.StackRoom s 16 →
      Program.computeBuiltInFunding fundingCfg premBiased oldPrice remBudget dt s =
        .ok (fSign, fundE6, nextPrem) s' →
      fundE6.toNat ≤ remBudget.toNat ∧
      (((fundingCfg >>> 32) &&& 0xFFFF).toNat ≤ MAX_FUND_8H_BPS.toNat →
        dt.toNat ≤ SLOTS_PER_8H.toNat →
        fundE6.toNat ≤ mulDivNat oldPrice.toNat
          (((fundingCfg >>> 32) &&& 0xFFFF).toNat * 100 * dt.toNat)
          (POS_SCALE.toNat * SLOTS_PER_8H.toNat))) :=
  trade_fee_and_funding_bounded
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault
    hTr h0 hLive0 hN hLiveN

/-- **MAINNET PROMISE 5 — Mark-Price Speed Limit & K=4 Blackout Survival**:
    Birth-frozen oracle/IM/MM/maxMove parameters, compiled per-slot speed-limit clamp,
    and K=4 blackout zero-bad-debt survival bound. -/
theorem mainnet_price_speed_limit_and_survival
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {mKey : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (h0 : c0.accts mKey = some a0) (hLive0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG a0)
    (hN : cN.accts mKey = some aN) (hLiveN : isLiveMktAcct MAINNET_PERCOLATOR_PROG aN) :
    (acctMktOracleAuth aN = acctMktOracleAuth a0 ∧
     acctMktMaxMoveBps aN = acctMktMaxMoveBps a0 ∧
     acctMktImBps aN = acctMktImBps a0 ∧
     acctMktMmBps aN = acctMktMmBps a0) ∧
    (∃ steps : List ChainStepPair,
      TraceLedger (OracleClampedStep mainnetDeploymentFacts) c0 cN steps ∧
      ∀ p ∈ steps, OracleMarkClamped MAINNET_PERCOLATOR_PROG p.cBefore p.cAfter) ∧
    (∀ (input : Ptr) (s s' : SvmState),
      64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleUpdateOracle input s = .ok () s' →
      ∃ (mkt oracleAuth : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
        parseStrict2 input PErr.aliasedAccounts s = .ok (mkt, oracleAuth, ix, progId) s ∧
        s.readU8 (oracleAuth + ABI.accIsSignerOffset) ≠ 0 ∧
        accKey s oracleAuth = readPubkey s (AccountView.dataPtr mkt + MktOff.oracleAuth) ∧
        (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr mkt).toNat →
         (AccountView.dataPtr mkt).toNat + MktOff.size.toNat < 2 ^ 64 →
          let mData := AccountView.dataPtr mkt
          let oldPrice := s.readU64 (mData + MktOff.markPrice)
          let newPrice := s'.readU64 (mData + MktOff.markPrice)
          let maxMoveBps := s.readU64 (mData + MktOff.maxMoveBps)
          let lastSlot := s.readU64 (mData + MktOff.lastOracleSlot)
          (0 < (s.readU64 (mData + MktOff.oiLong)).toNat ∨
           0 < (s.readU64 (mData + MktOff.oiShort)).toNat ∨
           0 < (s.readU64 (mData + MktOff.rawBasisLong)).toNat ∨
           0 < (s.readU64 (mData + MktOff.rawBasisShort)).toNat) →
          T5.natAbsDiff newPrice.toNat oldPrice.toNat ≤ (oldPrice.toNat * maxMoveBps.toNat) / BPS_DEN.toNat ∧
          (s.slot.toNat = lastSlot.toNat + 1 → 1 < maxMoveBps.toNat →
            T5.natAbsDiff newPrice.toNat oldPrice.toNat ≤
              (oldPrice.toNat * (maxMoveBps.toNat / 2)) / BPS_DEN.toNat))) ∧
    (∀ (effQty oldPrice newPrice effMaxMove imBps mmBps equity₀ : Nat),
      T5.natAbsDiff newPrice oldPrice ≤ (oldPrice * effMaxMove) / BPS_DEN.toNat →
      mmBps + effMaxMove ≤ imBps →
      T5.ceilDiv (T5.ceilDiv (effQty * oldPrice) POS_SCALE.toNat * imBps) BPS_DEN.toNat ≤ equity₀ →
      (T5.ceilDiv (effQty * oldPrice) POS_SCALE.toNat * mmBps) / BPS_DEN.toNat +
        T5.ceilDiv (effQty * T5.natAbsDiff newPrice oldPrice) POS_SCALE.toNat ≤ equity₀) ∧
    ((10_000 + 75) ^ 5 ≤ 10_381 * 10_000 ^ 4 ∧
     ∀ (qty P₀ ΔP imBps moveBps liqFeeEffBps eq₀ liqFee : Nat),
       ΔP * BPS_DEN.toNat ≤ P₀ * moveBps →
       moveBps + liqFeeEffBps ≤ imBps →
       (T7T8.ceilDiv (qty * P₀) POS_SCALE.toNat * imBps) / BPS_DEN.toNat ≤ eq₀ →
       liqFee ≤ (T7T8.ceilDiv (qty * P₀) POS_SCALE.toNat * liqFeeEffBps) / BPS_DEN.toNat →
       (qty * ΔP) / POS_SCALE.toNat + liqFee ≤ eq₀) :=
  price_speed_limit_and_survival
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault hTr h0 hLive0 hN hLiveN

/-- **MAINNET PROMISE 6 — Cross-Market Rug Isolation (TRUE P1, NO `hNoMktB`)**:
    Even if another market wipes 100% of cross-margined traders' shared free collateral to zero,
    market `B`'s total shortfall is bounded purely by `B`'s own `Σ (loss - posPnl - lockedMm)`,
    yielding zero contagion and zero ADL in `B` whenever `B`'s own moves stay within `posPnl + lockedMm`. -/
theorem mainnet_cross_market_rug_isolation
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {B : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0)
    (h0 : c0.accts B = some a0) (hLive0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG a0)
    (hDex0 : acctMktDex a0 = MAINNET_DEX)
    (hN : cN.accts B = some aN) (hLiveN : isLiveMktAcct MAINNET_PERCOLATOR_PROG aN) :
    ∃ L : MktTraceLedger mainnetDeploymentFacts B c0 cN,
      let sumShortfallB := listSum (L.events.map (·.shortfall))
      let sumFirewallB := listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm))
      sumShortfallB ≤ sumFirewallB ∧
      (acctMktDeficitMode a0 = 0 →
       (∀ r ∈ L.settleRecords, r.loss ≤ r.posPnl + r.lockedMm) →
       sumShortfallB = 0 ∧
       (∀ e ∈ L.events, e.shortfall = 0 ∧ e.adlTriggered = false) ∧
       acctMktDeficitMode aN = 0 ∧
       acctMktOiLong aN = acctMktRawBasisLong aN ∧
       acctMktOiShort aN = acctMktRawBasisShort aN ∧
       acctMktAdlLong aN = ADL_ONE ∧
       acctMktAdlShort aN = ADL_ONE) ∧
      (∀ (c1 c2 : Chain) (signers : List Pubkey)
         (w : PercolatorStepSummary mainnetDeploymentFacts c1 c2 signers)
         (r : SettleRecord),
        r ∈ w.core.settleRecords → r.mktKey ≠ B → ¬ w.core.dirtyKeys B →
        c2.accts B = c1.accts B) :=
  cross_market_rug_isolation
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault
    hTr hInv0 h0 hLive0 hDex0 hN hLiveN

/-- **MAINNET PROMISE 7 — Liquidation Only Below MM with Capped Fee & S1(a) Separation**:
    Every liquidation requires below-MM or bankruptcy, separates Mode 0 (`shortfall > 0`) from
    Mode 1 (`shortfall = 0`), caps fees, and leaves the other 7 legs bit-for-bit identical. -/
theorem mainnet_liquidation_only_below_mm_with_capped_fee
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {u pKey : Pubkey}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hAct0 : ChainActivePflOk mainnetDeploymentFacts u pKey c0)
    (hActN : ChainActivePflOk mainnetDeploymentFacts u pKey cN) :
    (∃ entries, BoundedLedgerChain mainnetDeploymentFacts u pKey c0 cN entries ∧
      ∀ e ∈ entries, ∀ mktKey slotIdx rec liq,
        e.event = .liquidation mktKey slotIdx rec liq →
        slotIdx < MAX_LEGS.toNat ∧
        rec.mktKey = mktKey ∧ rec.valid ∧
        SettleRecord.linkedToChain MAINNET_PERCOLATOR_PROG e.cBefore rec ∧ liq.valid ∧
        (liq.mode = 0 → 0 < liq.shortfall) ∧
        (liq.mode = 1 → liq.shortfall = 0) ∧
        (∃ a1 a2, e.cBefore.accts pKey = some a1 ∧ e.cAfter.accts pKey = some a2 ∧
          otherLegsBytesEq a1 a2 slotIdx ∧
          acctPflTotalCap a1 - ((acctPflCapital a1).toNat + (acctLegLockedMm a1 slotIdx).toNat) ≤
            acctPflTotalCap a2)) ∧
    (∀ (input : Ptr) (s s' : SvmState),
      64 ≤ s.stackSp.toNat → s.stackSp.toNat ≤ STACK_MEM_HI.toNat →
      Program.handleLiquidate input s = .ok () s' →
      ∃ (n : UInt64) (dex mkt pfl liqTok mint vaultPda tokProg : AccountView)
        (ix : LeanSVM.ByteSlice) (progId : Ptr) (slotIdx : UInt64)
        (mode : UInt8) (curSlot shortfall : UInt64) (sClk sSettle : SvmState),
        parseIxOnly input s = .ok (n, dex, ix, progId) s ∧
        Program.loadOptU8 ix.ptr ix.len 1 s = .ok mode s ∧
        Program.getClockSlot s = .ok curSlot sClk ∧
        Program.settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr pfl) slotIdx curSlot false true sClk = .ok shortfall sSettle ∧
        mode ≤ 1 ∧
        (mode = 0 → 0 < shortfall.toNat) ∧
        (mode = 1 → shortfall = 0) ∧
        s.readU8 (AccountView.dataPtr mkt + MktOff.status) = STATUS_ACTIVE ∧
        accKey s dex = readPubkey s (AccountView.dataPtr mkt + MktOff.dex) ∧
        accKey s dex = readPubkey s (AccountView.dataPtr pfl + PflOff.dex) ∧
        accKey s tokProg = splTokenProgId ∧
        accKey s mint = readPubkey s (AccountView.dataPtr dex + DexOff.quoteMint) ∧
        accKey s vaultPda = readPubkey s (AccountView.dataPtr dex + DexOff.vaultPda) ∧
        accKey s liqTok ≠ accKey s vaultPda) :=
  liquidation_only_below_mm_with_capped_fee
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault hTr hAct0 hActN

/-- **MAINNET PROMISE 8 — Whole-Trace ADL Only on Own-Market Bankruptcy & Value Haircut Bound**:
    Across EVERY step of the trace, ADL triggers ONLY when `0 < e.shortfall`, total market value
    obeys the exact pure-`Nat` conservation identity, and cumulative haircuts are bounded by
    `R_N + sumDustB + sumShortfallB ≤ R_N + sumDustB + sumFirewallB`. -/
theorem mainnet_adl_only_on_own_market_bankruptcy_and_value_bounded
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {B : Pubkey} {a0 aN : ChainAcct}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0)
    (h0 : c0.accts B = some a0) (hLive0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG a0)
    (hDex0 : acctMktDex a0 = MAINNET_DEX)
    (hN : cN.accts B = some aN) (hLiveN : isLiveMktAcct MAINNET_PERCOLATOR_PROG aN) :
    ChainMktNoBankruptcyNoAdl MAINNET_PERCOLATOR_PROG aN ∧
    ChainMktAdlProRataInv MAINNET_PERCOLATOR_PROG aN ∧
    ChainMktFrontingInv MAINNET_PERCOLATOR_PROG aN ∧
    AdlScaleBound aN ∧
    (∀ rawB : Nat,
      (0 < (acctMktRawBasisLong aN).toNat →
        let effL := mulDivNat rawB (acctMktAdlLong aN).toNat ADL_ONE.toNat
        let idealL := mulDivNat rawB (acctMktOiLong aN).toNat (acctMktRawBasisLong aN).toNat
        effL ≤ idealL ∧ idealL ≤ effL + rawB / ADL_ONE.toNat + 1) ∧
      (0 < (acctMktRawBasisShort aN).toNat →
        let effS := mulDivNat rawB (acctMktAdlShort aN).toNat ADL_ONE.toNat
        let idealS := mulDivNat rawB (acctMktOiShort aN).toNat (acctMktRawBasisShort aN).toNat
        effS ≤ idealS ∧ idealS ≤ effS + rawB / ADL_ONE.toNat + 1)) ∧
    ∃ L : MktTraceLedger mainnetDeploymentFacts B c0 cN,
      let sumGainB := listSum (L.events.map (·.gain))
      let sumLossB := listSum (L.events.map (·.loss))
      let sumShortfallB := listSum (L.events.map (·.shortfall))
      let sumHaircutB := listSum (L.events.map (·.haircut))
      let sumFrontWriteOffB := listSum (L.events.map (·.frontWriteOff))
      let sumDustB := listSum (L.events.map (·.dust))
      let sumFirewallB := listSum (L.settleRecords.map (fun r => r.loss - r.posPnl - r.lockedMm))
      (∀ e ∈ L.events, e.adlTriggered = true → 0 < e.shortfall) ∧
      sumHaircutB + sumFrontWriteOffB + (acctMktTotalPosPnl aN).toNat +
        (acctMktRealizedPool a0).toNat + (acctMktInsFronted aN).toNat + sumLossB =
        (acctMktTotalPosPnl a0).toNat + (acctMktRealizedPool aN).toNat +
          (acctMktInsFronted a0).toNat + sumDustB + sumGainB + sumShortfallB ∧
      ((acctMktTotalPosPnl a0).toNat = 0 →
       (acctMktRealizedPool a0).toNat = 0 →
       (acctMktInsFronted a0).toNat = 0 →
       sumGainB ≤ sumLossB →
       sumHaircutB + sumFrontWriteOffB + (acctMktInsFronted aN).toNat ≤
         (acctMktRealizedPool aN).toNat + sumDustB + sumShortfallB ∧
       sumHaircutB + sumFrontWriteOffB + (acctMktInsFronted aN).toNat ≤
         (acctMktRealizedPool aN).toNat + sumDustB + sumFirewallB) :=
  adl_only_on_own_market_bankruptcy_and_value_bounded
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault
    hTr hInv0 h0 hLive0 hDex0 hN hLiveN

/-- **MAINNET PROMISE 9 — Winnings Paid Pro-Rata with No Queue-Jumping**:
    Deficit-mode escrow prevents early winners from draining the pool ahead of others, floored
    pro-rata payouts never dilute later claimants, and every `.claimResolved` pays exact pro-rata. -/
theorem mainnet_winnings_paid_prorata_no_queue_jumping
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {u pKey : Pubkey}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hAct0 : ChainActivePflOk mainnetDeploymentFacts u pKey c0)
    (hActN : ChainActivePflOk mainnetDeploymentFacts u pKey cN) :
    (∀ (p p2 R T : Nat), p < T →
      mulDivNat p2 R T ≤ mulDivNat p2 (R - mulDivNat p R T) (T - p)) ∧
    (∀ (ps : List Nat) (R T : Nat), 0 < T → listSum ps ≤ T →
      listSum (ps.map (fun p => mulDivNat p R T)) ≤ R) ∧
    (∃ entries, BoundedLedgerChain mainnetDeploymentFacts u pKey c0 cN entries ∧
      ∀ e ∈ entries, ∀ mktKey slotIdx posPnl resNum resDen payout,
        e.event = .claimResolved mktKey slotIdx posPnl resNum resDen payout →
        payout = (if resDen = 0 ∨ posPnl = 0 then 0 else mulDivNat posPnl resNum resDen) ∧
        (resNum ≤ resDen → payout ≤ posPnl)) :=
  let h := winnings_paid_prorata_no_queue_jumping
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault hTr hAct0 hActN
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **MAINNET PROMISE 10 — Bounded Outage Exit**:
    Stale-oracle markets can always be exited in `≤ OI₀ + 4` permissionless compiled transactions,
    and an unrelated dead market never blocks exiting a healthy market. -/
theorem mainnet_outage_exit_bounded_slots_and_txs :
    (∀ {s₀ s₁ s₂ s₃ s₄ s₅ : SvmState} {oi₀ k : Nat} {in14 in16 in17 in7 : Ptr},
      Program.dispatch in14 s₀ = .ok () s₁ →
      (Liveness.DispatchTrace s₁ s₂ k ∧ k ≤ oi₀) →
      Program.dispatch in16 s₂ = .ok () s₃ →
      Program.dispatch in17 s₃ = .ok () s₄ →
      Program.dispatch in7  s₄ = .ok () s₅ →
      ∃ totalTxs : Nat, totalTxs ≤ oi₀ + 4 ∧ Liveness.DispatchTrace s₀ s₅ totalTxs) ∧
    (∀ {α : Type} {R W : UInt64 → Prop} {m : SolanaM α},
      ReadsWithin R m → WritesWithin W m →
      ∀ (mktDead : AccountView),
        (∀ x, R x → ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x) →
        ∀ {s₁ s₂ s₁' : SvmState} {a : α},
          (∀ x, ¬ inSpan (AccountView.dataPtr mktDead) MktOff.size x → s₁.mem x = s₂.mem x) →
          StateAgreeOn (fun _ => False) s₁ s₂ →
          m s₁ = .ok a s₁' →
          ∃ s₂', m s₂ = .ok a s₂' ∧ StateAgreeOn R s₁' s₂' ∧ memEqOutside s₂'.mem s₂.mem W) :=
  outage_exit_bounded_slots_and_txs

/-- **MAINNET PROMISE 11 — LP No Dilution, Insurance Monotonicity, AMM Edge & Reward Auction**:
    Non-signing insurance LPs keep exact shares, monotone per-share NAV, and non-decreasing floored
    redemption (zero bad-debt drain), alongside share-pool anti-inflation (`T6`), AMM edge (`T7T8`),
    and reward auction solvency (`T9`). -/
theorem mainnet_lp_no_dilution_or_self_trade_drain
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {u mKey rKey : Pubkey} {r0 m0 mN : ChainAcct}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0)
    (hU : UserNeverSigns (df := mainnetDeploymentFacts)
            (mainnetPercolatorTCB hUnique) allowedSigners mainnetAllowedInboundPdas u)
    (hR0 : c0.accts rKey = some r0) (hLiveR0 : isLiveInsAcct MAINNET_PERCOLATOR_PROG r0)
    (hOwnR0 : acctInsOwner r0 = u) (hMktR0 : acctInsMarket r0 = mKey)
    (hPosSh : 0 < (acctInsShares r0).toNat)
    (hM0 : c0.accts mKey = some m0) (hLiveM0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG m0)
    (hDexM0 : acctMktDex m0 = MAINNET_DEX)
    (hMN : cN.accts mKey = some mN) (hLiveMN : isLiveMktAcct MAINNET_PERCOLATOR_PROG mN) :
    (∃ rN, cN.accts rKey = some rN ∧ isLiveInsAcct MAINNET_PERCOLATOR_PROG rN ∧
      acctInsOwner rN = u ∧ acctInsMarket rN = mKey ∧
      acctInsShares rN = acctInsShares r0 ∧
      acctMktMaxFrontBps mN = acctMktMaxFrontBps m0 ∧
      0 < (acctMktTotalInsShares m0).toNat ∧
      0 < (acctMktTotalInsShares mN).toNat ∧
      (acctMktInsFronted mN).toNat * BPS_DEN.toNat ≤
        ((acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat) * (acctMktMaxFrontBps mN).toNat ∧
      (acctMktMaxFrontBps m0 = 0 →
        (acctMktInsurance m0).toNat * (acctMktTotalInsShares mN).toNat ≤
          (acctMktInsurance mN).toNat * (acctMktTotalInsShares m0).toNat ∧
        ((acctInsShares r0).toNat * (acctMktInsurance m0).toNat) / (acctMktTotalInsShares m0).toNat ≤
          ((acctInsShares rN).toNat * (acctMktInsurance mN).toNat) / (acctMktTotalInsShares mN).toNat) ∧
      (MktNeverResolvedOnTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
          allowedSigners mainnetAllowedInboundPdas mKey c0 cN →
        ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat) * (acctMktTotalInsShares mN).toNat ≤
          ((acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat) * (acctMktTotalInsShares m0).toNat ∧
        ((acctInsShares r0).toNat * ((acctMktInsurance m0).toNat + (acctMktInsFronted m0).toNat)) /
            (acctMktTotalInsShares m0).toNat ≤
          ((acctInsShares rN).toNat * ((acctMktInsurance mN).toNat + (acctMktInsFronted mN).toNat)) /
            (acctMktTotalInsShares mN).toNat)) ∧
    (∀ amount totSh nav : Nat, 0 < totSh → 0 < nav →
      (((amount * totSh) / nav) * (nav + amount)) / (totSh + (amount * totSh) / nav) ≤ amount) ∧
    (∀ don amount deadSh : Nat, deadSh < amount →
      (amount * (don + amount)) / (don + amount) = amount ∧
      ((amount - deadSh) * (don + amount)) / (don + amount) = amount - deadSh) ∧
    (∀ (markP feedP confPad edgeBps markHi ask : Nat),
      T7T8.ammNonReducingBuyQuote markP feedP confPad edgeBps markHi = some ask →
      ask ≤ markHi ∧ max markP feedP + confPad + ((max markP feedP + confPad) * edgeBps) / BPS_DEN.toNat = ask) ∧
    (∀ (markP feedP confPad edgeBps markLo bid : Nat),
      T7T8.ammNonReducingSellQuote markP feedP confPad edgeBps markLo = some bid →
      markLo ≤ bid ∧ 0 < bid) ∧
    (∀ (Q Bvirt : Nat) (bids : List Nat) (b : Nat), Bvirt > 0 →
      RewardModule.epochQuotePaidNat Q bids.sum Bvirt + RewardModule.epochRolloverNat Q bids.sum Bvirt = Q ∧
      (bids.map (fun bi => RewardModule.batchPayoutNat Q bi bids.sum Bvirt)).sum ≤
        RewardModule.epochQuotePaidNat Q bids.sum Bvirt ∧
      RewardModule.batchPayoutNat Q b bids.sum Bvirt * Bvirt ≤ Q * b) :=
  lp_no_dilution_or_self_trade_drain
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault
    hTr hInv0 hU hR0 hLiveR0 hOwnR0 hMktR0 hPosSh hM0 hLiveM0 hDexM0 hMN hLiveMN

/-- **MAINNET PROMISE 12 — Frozen Market Rules & No Admin**:
    DEX and Market birth bytes are permanently frozen, `MAGIC_CLOSED` is absorbing, and all deleted
    admin opcodes unconditionally fail across Core, `OracleAdapter`, and `OracleAmmMatcher`. -/
theorem mainnet_market_rules_frozen_no_admin
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {d0 : ChainAcct}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0)
    (hd0 : c0.accts MAINNET_DEX = some d0) :
    (∃ dN, cN.accts MAINNET_DEX = some dN ∧ isLiveDexAcct MAINNET_PERCOLATOR_PROG dN ∧
      ∀ i, DexBirthFrozenOff i → byteArrayRead dN.data i = byteArrayRead d0.data i) ∧
    (∀ mKey a0 aN,
      c0.accts mKey = some a0 → isLiveMktAcct MAINNET_PERCOLATOR_PROG a0 →
      cN.accts mKey = some aN → isLiveMktAcct MAINNET_PERCOLATOR_PROG aN →
      ∀ i, MktBirthFrozenOff i → byteArrayRead aN.data i = byteArrayRead a0.data i) ∧
    (∀ k a0, c0.accts k = some a0 → isClosedAcct MAINNET_PERCOLATOR_PROG a0 →
      ∃ aN, cN.accts k = some aN ∧ isClosedAcct MAINNET_PERCOLATOR_PROG aN) ∧
    (∀ (input : Ptr) (s s1 : SvmState) (n : UInt64) (acc0 : AccountView)
       (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s1 →
      1 ≤ ix.len.toNat →
      isDeadOp (s.readU8 ix.ptr) →
      Program.dispatch input s = .err PErr.invalidInstruction s) :=
  let h := market_rules_frozen_no_admin
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault hTr hInv0 hd0
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **MAINNET PROMISE 13 — Exact & Bounded Account Balance Ledger**:
    Every collateral change on an active portfolio decomposes into a concrete `BoundedLedgerChain`
    of typed, bounded events telescoping to exact `totalCap_N - totalCap_0` (zero arbitrary `capDelta`). -/
theorem mainnet_account_balance_ledger_exact_and_bounded
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {u pKey : Pubkey}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hAct0 : ChainActivePflOk mainnetDeploymentFacts u pKey c0)
    (hActN : ChainActivePflOk mainnetDeploymentFacts u pKey cN) :
    ∃ entries,
      BoundedLedgerChain mainnetDeploymentFacts u pKey c0 cN entries ∧
      (chainPflTotalCap cN pKey : Int) - (chainPflTotalCap c0 pKey : Int) =
        traceNetDelta pKey entries ∧
      (∀ e ∈ entries, ∀ mktKey mode qty execPrice settleLoss fee spreadPaid spreadRecv,
        e.event = .signedTrade mktKey mode qty execPrice settleLoss fee spreadPaid spreadRecv →
        u ∈ e.signers ∧
        ∃ a1 a2 m1,
          e.cBefore.accts pKey = some a1 ∧
          e.cAfter.accts pKey = some a2 ∧
          e.cBefore.accts mktKey = some m1 ∧
          isLiveMktAcct MAINNET_PERCOLATOR_PROG m1 ∧
          fee ≤ maxTradeFeeNat mode qty (acctMktMarkPrice m1).toNat (acctMktTradeFeeBps m1).toNat ∧
          spreadPaid ≤ maxTradeSpreadNat mode qty execPrice (acctMktMarkPrice m1).toNat ∧
          acctPflTotalCap a1 ≤ acctPflTotalCap a2 + settleLoss + fee + spreadPaid ∧
          (mode ≠ 4 ∨ PflLegsClean a1 → settleLoss ≤ acctPflMktLossSum m1 a1)) ∧
      (∀ e ∈ entries, ∀ legs isTaker,
        e.event = .matcherTrade legs isTaker →
        ∃ a1 a2,
          e.cBefore.accts pKey = some a1 ∧
          e.cAfter.accts pKey = some a2 ∧
          (∀ l ∈ legs, MatcherTradeLeg.valid mainnetDeploymentFacts e.cBefore a1 l) ∧
          acctPflTotalCap a1 ≤
            acctPflTotalCap a2 + listSum (legs.map (·.settleLoss)) +
              listSum (legs.map (·.fee)) + listSum (legs.map (·.spreadPaid))) :=
  account_balance_ledger_exact_and_bounded
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault hTr hAct0 hActN

/-! ===========================================================================
    SECTION 3: W1 (`SanitizedTx`) & W4 (FROZEN `LoaderLinkedTrace`) MAINNET LIFTS
    =========================================================================== -/

/-- **W1 Concrete Mainnet-Beta Multi-Instruction `SanitizedTx` Lift**:
    ANY Agave signed multi-instruction `SanitizedTx` executed via `execMultiIxTx` preserves
    `ChainGlobalInv` and refines both `PercolatorAgaveTrace` and `ExtendedChainTrace` — so ALL
    trace-level user promises hold automatically across arbitrary atomic multi-instruction txs. -/
theorem mainnet_sanitized_multiIx_preserves_promises
    (hUnique : MainnetVaultUnique)
    {allowedSigners : Pubkey → Prop} {hCpi : VerifyCpiHandler}
    {extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain}
    {verifySig : Ed25519Verifier} {msgBytes : ByteArray}
    {c : Chain} {msg : SolanaMessage} {sigs : List ByteArray}
    (hSan : SanitizedTx verifySig msgBytes c msg sigs)
    (hCrypto : Ed25519CryptoAssumptions verifySig ConcreteIsOffCurvePda allowedSigners)
    (hPol : CpiPolicyAgave MAINNET_PERCOLATOR_PROG hCpi)
    (hCpiMode : hCpi = defaultCpiHandler ∨
      ∀ ix ∈ msg.instructions, ixProgramId msg ix = MAINNET_PERCOLATOR_PROG →
        1 ≤ ix.data.size ∧ byteArrayRead ix.data 0 = IxOp.tradeWithMatcher)
    (hExtSound : ∀ extPid c1 metas signers ixData c2,
      extPid ≠ MAINNET_PERCOLATOR_PROG →
      (∀ k ∈ signers, allowedSigners k ∧ ¬ ConcreteIsOffCurvePda k) →
      extExec extPid c1 metas signers ixData = some c2 →
      AgaveExternalIxStep extPid ConcreteIsOffCurvePda (fun k => k = MAINNET_VAULT_PDA)
        allowedSigners c1 c2)
    (hDataBoundStep : ∀ ix ∈ msg.instructions, ∀ c1 c2,
      ChainDataBounded c1 →
      execCompiledIx MAINNET_PERCOLATOR_PROG Program.dispatch hCpi extExec msg c1 ix = some c2 →
      ChainDataBounded c2)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c) :
    let c' := execMultiIxTx MAINNET_PERCOLATOR_PROG Program.dispatch hCpi extExec msg c
    PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
      allowedSigners mainnetAllowedInboundPdas c c' ∧
    ExtendedChainTrace MAINNET_PERCOLATOR_PROG Program.dispatch ConcreteIsOffCurvePda
      (fun k => k = MAINNET_VAULT_PDA) allowedSigners mainnetAllowedInboundPdas c c' ∧
    ChainGlobalInv mainnetDeploymentFacts c' :=
  sanitized_multiIx_preserves_promises
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault
    hSan hCrypto hPol hCpiMode hExtSound hDataBoundStep hInv0

/-- **W4 Concrete Mainnet-Beta Frozen `LoaderLinkedTrace` Lift**:
    Once `MAINNET_UPGRADE_AUTHORITY` (`A3Mu…`) burns upgrade authority to `None` on all 4 programs
    (`mainnetAllProgramsFrozen`), every `PercolatorLoaderLinkedTrace` keeps `pdPerc` permanently
    frozen with identical certified ELF bytes, preserves `ChainGlobalInv`, and refines
    `PercolatorAgaveTrace` (inheriting ALL 13 user promises!). -/
theorem mainnet_frozen_loaderLinked_promises
    (hUnique : MainnetVaultUnique)
    {pdPerc pdOrac pdAmm pdRew : Pubkey}
    {execOfBytes : ByteArray → Ptr → SolanaM Unit}
    {elfBytes : ByteArray} {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {a0 : ChainAcct}
    (hTr : PercolatorLoaderLinkedTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             pdPerc execOfBytes allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hPd0 : c0.accts pdPerc = some a0)
    (hAllFrozen : mainnetAllProgramsFrozen c0 pdPerc pdOrac pdAmm pdRew)
    (hHolds0 : programDataHoldsElf elfBytes a0)
    (hExactSize : a0.data.size = PROGRAM_DATA_HEADER_SIZE + elfBytes.size)
    (hExecElf : execOfBytes elfBytes = Program.dispatch)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0) :
    (∃ aN, cN.accts pdPerc = some aN ∧ aN.isFrozenProgramData ∧
      programDataHoldsElf elfBytes aN ∧
      liveElfBytes cN pdPerc = elfBytes) ∧
    ChainGlobalInv mainnetDeploymentFacts cN ∧
    PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
      allowedSigners mainnetAllowedInboundPdas c0 cN :=
  mainnet_frozen_loaderLinked_preserves_promises hUnique
    (mainnet_dispatch_summary hUnique) hTr hPd0 hAllFrozen hHolds0 hExactSize hExecElf hInv0

/-! ===========================================================================
    SECTION 4: MAINNET PRIZES 1–3 BOUNTY COROLLARY (1 HYPOTHESIS: `hUnique`)
    =========================================================================== -/

/-- **Mainnet-Beta Prizes 1–3 Bounty Corollary (`mainnet_bounty_not_claimable`)**:
    Over ANY `PercolatorAgaveTrace` where `MAINNET_BOUNTY_OWNER` (`A3Mu…`) does not sign
    (`¬ allowedSigners MAINNET_BOUNTY_OWNER`), taking ONLY 1 cryptographic hypothesis (`hUnique`):
    1. **Global 4-bucket vault solvency** (`C+I+R+F = V ≤ T_actual`) holds at `cN`.
    2. **Prize 1 (BTC Insurance Receipt `MAINNET_PRIZE1_BTC_INS`)**: stays live with exact share
       count, monotone per-share NAV, and non-decreasing floored USDC redemption value.
    3. **Prize 2 (ETH Insurance Receipt `MAINNET_PRIZE2_ETH_INS`)**: stays live with exact share
       count, monotone per-share NAV, and non-decreasing floored USDC redemption value.
    4. **Prize 3 (Loose Idle Portfolio `MAINNET_PRIZE3_LOOSE`)**: stays live with `matcherCtx = 0`,
       all 8 leg slots inactive, and non-decreasing USDC capital (`cap₀ ≤ capₙ`).
    *(Prizes 4 & 5 — cross-margin portfolio & AMM vault — are intentionally excluded because they
    are claimable by design through honest directional price moves, funding, or LVR.)* -/
theorem mainnet_bounty_not_claimable
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {btcMkt ethMkt : Pubkey}
    {r1_0 m1_0 m1_N r2_0 m2_0 m2_N p3_0 : ChainAcct}
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0)
    (hNoOwnerSig : ¬ allowedSigners MAINNET_BOUNTY_OWNER)
    -- Prize 1 initial state (BTC Insurance LP, `maxFrontBps = 0` cash NAV)
    (hR1 : c0.accts MAINNET_PRIZE1_BTC_INS = some r1_0)
    (hLiveR1 : isLiveInsAcct MAINNET_PERCOLATOR_PROG r1_0)
    (hOwnR1 : acctInsOwner r1_0 = MAINNET_BOUNTY_OWNER)
    (hMktR1 : acctInsMarket r1_0 = btcMkt)
    (hPosR1 : 0 < (acctInsShares r1_0).toNat)
    (hM1_0 : c0.accts btcMkt = some m1_0) (hLiveM1_0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG m1_0)
    (hDexM1_0 : acctMktDex m1_0 = MAINNET_DEX)
    (hMax1 : acctMktMaxFrontBps m1_0 = 0)
    (hM1_N : cN.accts btcMkt = some m1_N) (hLiveM1_N : isLiveMktAcct MAINNET_PERCOLATOR_PROG m1_N)
    -- Prize 2 initial state (ETH Insurance LP, `maxFrontBps = 0` cash NAV)
    (hR2 : c0.accts MAINNET_PRIZE2_ETH_INS = some r2_0)
    (hLiveR2 : isLiveInsAcct MAINNET_PERCOLATOR_PROG r2_0)
    (hOwnR2 : acctInsOwner r2_0 = MAINNET_BOUNTY_OWNER)
    (hMktR2 : acctInsMarket r2_0 = ethMkt)
    (hPosR2 : 0 < (acctInsShares r2_0).toNat)
    (hM2_0 : c0.accts ethMkt = some m2_0) (hLiveM2_0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG m2_0)
    (hDexM2_0 : acctMktDex m2_0 = MAINNET_DEX)
    (hMax2 : acctMktMaxFrontBps m2_0 = 0)
    (hM2_N : cN.accts ethMkt = some m2_N) (hLiveM2_N : isLiveMktAcct MAINNET_PERCOLATOR_PROG m2_N)
    -- Prize 3 initial state (Idle Loose Portfolio)
    (hP3 : c0.accts MAINNET_PRIZE3_LOOSE = some p3_0)
    (hLiveP3 : isLivePflAcct MAINNET_PERCOLATOR_PROG p3_0)
    (hDexP3 : acctPflDex p3_0 = MAINNET_DEX)
    (hOwnP3 : acctPflOwner p3_0 = MAINNET_BOUNTY_OWNER)
    (hNoMatcherP3 : acctPflMatcherCtx p3_0 = Pubkey.zero)
    (hIdleP3 : ∀ i < MAX_LEGS.toNat, acctLegActive p3_0 i = 0) :
    ChainDexConserved mainnetDeploymentFacts cN ∧
    -- Prize 1 protected
    (∃ r1_N, cN.accts MAINNET_PRIZE1_BTC_INS = some r1_N ∧
      isLiveInsAcct MAINNET_PERCOLATOR_PROG r1_N ∧
      acctInsOwner r1_N = MAINNET_BOUNTY_OWNER ∧
      acctInsMarket r1_N = btcMkt ∧
      acctInsShares r1_N = acctInsShares r1_0 ∧
      ((acctInsShares r1_0).toNat * (acctMktInsurance m1_0).toNat) / (acctMktTotalInsShares m1_0).toNat ≤
        ((acctInsShares r1_N).toNat * (acctMktInsurance m1_N).toNat) / (acctMktTotalInsShares m1_N).toNat) ∧
    -- Prize 2 protected
    (∃ r2_N, cN.accts MAINNET_PRIZE2_ETH_INS = some r2_N ∧
      isLiveInsAcct MAINNET_PERCOLATOR_PROG r2_N ∧
      acctInsOwner r2_N = MAINNET_BOUNTY_OWNER ∧
      acctInsMarket r2_N = ethMkt ∧
      acctInsShares r2_N = acctInsShares r2_0 ∧
      ((acctInsShares r2_0).toNat * (acctMktInsurance m2_0).toNat) / (acctMktTotalInsShares m2_0).toNat ≤
        ((acctInsShares r2_N).toNat * (acctMktInsurance m2_N).toNat) / (acctMktTotalInsShares m2_N).toNat) ∧
    -- Prize 3 protected
    (∃ p3_N, cN.accts MAINNET_PRIZE3_LOOSE = some p3_N ∧
      isLivePflAcct MAINNET_PERCOLATOR_PROG p3_N ∧
      acctPflOwner p3_N = MAINNET_BOUNTY_OWNER ∧
      acctPflDex p3_N = MAINNET_DEX ∧
      acctPflMatcherCtx p3_N = Pubkey.zero ∧
      (acctPflCapital p3_0).toNat ≤ (acctPflCapital p3_N).toNat ∧
      (∀ i < MAX_LEGS.toNat, acctLegActive p3_N i = 0)) := by
  have hNever := mainnet_bountyOwner_neverSigns hUnique hNoOwnerSig
  have ⟨hCons, hIdle⟩ := mainnet_deposit_credited_and_vault_solvent hUnique hTr hInv0
  have hP1 := (mainnet_lp_no_dilution_or_self_trade_drain hUnique hTr hInv0 hNever
    hR1 hLiveR1 hOwnR1 hMktR1 hPosR1 hM1_0 hLiveM1_0 hDexM1_0 hM1_N hLiveM1_N).1
  have hP2 := (mainnet_lp_no_dilution_or_self_trade_drain hUnique hTr hInv0 hNever
    hR2 hLiveR2 hOwnR2 hMktR2 hPosR2 hM2_0 hLiveM2_0 hDexM2_0 hM2_N hLiveM2_N).1
  rcases hP1 with ⟨r1_N, hR1N, hLiveR1N, hOwn1N, hMkt1N, hSh1N, _, _, _, _, hCash1, _⟩
  rcases hP2 with ⟨r2_N, hR2N, hLiveR2N, hOwn2N, hMkt2N, hSh2N, _, _, _, _, hCash2, _⟩
  exact ⟨hCons,
    ⟨r1_N, hR1N, hLiveR1N, hOwn1N, hMkt1N, hSh1N, (hCash1 hMax1).2⟩,
    ⟨r2_N, hR2N, hLiveR2N, hOwn2N, hMkt2N, hSh2N, (hCash2 hMax2).2⟩,
    hIdle MAINNET_BOUNTY_OWNER MAINNET_PRIZE3_LOOSE p3_0
      hNever hP3 hLiveP3 hDexP3 hOwnP3 hNoMatcherP3 hIdleP3⟩

/-! ===========================================================================
    SECTION 4B: FLAGSHIP CROSS-MARGIN, FRONTING & CONSTRUCTIVE GENESIS THEOREMS
    =========================================================================== -/

/-- **MAINNET FLAGSHIP SCENARIO A — Good Market Users & Insurance Immune to Bad Market Blow-Up**:
    Even when a cross-margined trader holds positions in Good Market `mG` (even with
    `maxFrontBps_G > 0` insurance fronting enabled) AND Bad Market `_mR ≠ mG`, and `_mR` blows up,
    wipes `freeCap` to `$0`, goes bankrupt, and triggers ADL on `_mR`: whenever `mG`'s own
    byte-linked settlement losses stay within each leg's `mG`-locked margin + `posPnl`, `mG`
    suffers `$0` shortfall, `$0` ADL/bankruptcy haircut, and `$0` insurance LP NAV loss! -/
theorem mainnet_good_market_users_and_insurance_immune_to_bad_market_blowup
    (hUnique : MainnetVaultUnique) {allowedSigners : Pubkey → Prop}
    {c0 cN : Chain} {mG _mR : Pubkey} {aG0 aGN : ChainAcct}
    (hMktNe : _mR ≠ mG)
    (hTr : PercolatorAgaveTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
             allowedSigners mainnetAllowedInboundPdas c0 cN)
    (hInv0 : ChainGlobalInv mainnetDeploymentFacts c0)
    (hG0 : c0.accts mG = some aG0) (hLiveG0 : isLiveMktAcct MAINNET_PERCOLATOR_PROG aG0)
    (hDexG0 : acctMktDex aG0 = MAINNET_DEX)
    (hHealthyG0 : acctMktDeficitMode aG0 = 0)
    (hGN : cN.accts mG = some aGN) (hLiveGN : isLiveMktAcct MAINNET_PERCOLATOR_PROG aGN)
    (hNoResG : MktNeverResolvedOnTrace mainnetDeploymentFacts (mainnetPercolatorTCB hUnique)
                 allowedSigners mainnetAllowedInboundPdas mG c0 cN) :
    ChainDexConserved mainnetDeploymentFacts cN ∧
    (acctMktInsFronted aGN).toNat * BPS_DEN.toNat ≤
      ((acctMktInsurance aGN).toNat + (acctMktInsFronted aGN).toNat) * (acctMktMaxFrontBps aGN).toNat ∧
    (∃ L : MktTraceLedger mainnetDeploymentFacts mG c0 cN,
      (∀ r ∈ L.settleRecords, r.loss ≤ r.posPnl + r.lockedMm) →
        acctMktDeficitMode aGN = 0 ∧
        listSum (L.events.map (·.shortfall)) = 0 ∧
        (∀ e ∈ L.events, e.shortfall = 0 ∧ e.adlTriggered = false) ∧
        acctMktOiLong aGN = acctMktRawBasisLong aGN ∧
        acctMktOiShort aGN = acctMktRawBasisShort aGN ∧
        acctMktAdlLong aGN = ADL_ONE ∧
        acctMktAdlShort aGN = ADL_ONE ∧
        acctMktAdlLong aGN = acctMktAdlLong aG0 ∧
        acctMktAdlShort aGN = acctMktAdlShort aG0 ∧
        ((acctMktTotalPosPnl aG0).toNat = 0 →
         (acctMktRealizedPool aG0).toNat = 0 →
         (acctMktInsFronted aG0).toNat = 0 →
         listSum (L.events.map (·.gain)) ≤ listSum (L.events.map (·.loss)) →
         listSum (L.events.map (·.haircut)) + listSum (L.events.map (·.frontWriteOff)) +
           (acctMktInsFronted aGN).toNat ≤
           (acctMktRealizedPool aGN).toNat + listSum (L.events.map (·.dust)))) ∧
    (∀ (u rKey : Pubkey) (r0 : ChainAcct),
      UserNeverSigns (df := mainnetDeploymentFacts)
        (mainnetPercolatorTCB hUnique) allowedSigners mainnetAllowedInboundPdas u →
      c0.accts rKey = some r0 → isLiveInsAcct MAINNET_PERCOLATOR_PROG r0 →
      acctInsOwner r0 = u → acctInsMarket r0 = mG →
      0 < (acctInsShares r0).toNat →
      ∃ rN, cN.accts rKey = some rN ∧ isLiveInsAcct MAINNET_PERCOLATOR_PROG rN ∧
        acctInsOwner rN = u ∧ acctInsMarket rN = mG ∧
        acctInsShares rN = acctInsShares r0 ∧
        ((acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat) * (acctMktTotalInsShares aGN).toNat ≤
          ((acctMktInsurance aGN).toNat + (acctMktInsFronted aGN).toNat) * (acctMktTotalInsShares aG0).toNat ∧
        ((acctInsShares r0).toNat * ((acctMktInsurance aG0).toNat + (acctMktInsFronted aG0).toNat)) /
            (acctMktTotalInsShares aG0).toNat ≤
          ((acctInsShares rN).toNat * ((acctMktInsurance aGN).toNat + (acctMktInsFronted aGN).toNat)) /
            (acctMktTotalInsShares aGN).toNat ∧
        (acctMktMaxFrontBps aG0 = 0 →
          (acctMktInsurance aG0).toNat * (acctMktTotalInsShares aGN).toNat ≤
            (acctMktInsurance aGN).toNat * (acctMktTotalInsShares aG0).toNat)) :=
  good_market_users_and_insurance_immune_to_bad_market_blowup
    (mainnet_dispatch_summary hUnique) mainnet_inboundPdas_avoid_vault
    hMktNe hTr hInv0 hG0 hLiveG0 hDexG0 hHealthyG0 hGN hLiveGN hNoResG

/-- **MAINNET FLAGSHIP SCENARIO B — Bounded Insurance Fronting & Senior Repayment**:
    1-step fronting of backed `posPnl` into shared cross-margin `freeCap` (without cranking losers),
    capped by `maxFrontBps`, preserving `I + F`, and repaid 100% senior on every loser credit. -/
theorem mainnet_fronted_profit_reusable_across_markets :
    (∀ (dData mData fData posPnl curSlot ret : UInt64) (s s' : SvmState),
      KernelSpecs.DexPtrValid dData → KernelSpecs.MktPtrValid mData → KernelSpecs.PflPtrValid fData →
      spansDisjoint dData DexOff.size mData MktOff.size →
      spansDisjoint dData DexOff.size fData PflOff.size →
      spansDisjoint mData MktOff.size fData PflOff.size →
      KernelSpecs.StackRoom s 8 →
      let mR := (s.readU64 (mData + MktOff.realizedPool)).toNat
      let mP := (s.readU64 (mData + MktOff.totalPosPnl)).toNat
      let mI := (s.readU64 (mData + MktOff.insurance)).toNat
      let mF := (s.readU64 (mData + MktOff.insFronted)).toNat
      let maxBps := (s.readU16 (mData + MktOff.maxFrontBps)).toNat
      let rampSlot := s.readU64 (mData + MktOff.lastRampSlot)
      0 < posPnl.toNat → posPnl.toNat ≤ mP → mR < mP →
      s.readU8 (mData + MktOff.status) = STATUS_ACTIVE →
      s.readU8 (mData + MktOff.deficitMode) = 0 →
      s.readU64 (mData + MktOff.adlLong) = ADL_ONE →
      s.readU64 (mData + MktOff.adlShort) = ADL_ONE →
      (rampSlot = 0 ∨ curSlot < rampSlot ∨ RAMP_FRONT_COOLDOWN < curSlot - rampSlot) →
      0 < maxBps → maxBps ≤ BPS_DEN.toNat →
      mP - mR ≤ mI →
      (mF + (mP - mR)) * BPS_DEN.toNat ≤ (mI + mF) * maxBps →
      Program.realizeWinnerPnl dData mData fData posPnl curSlot false s = .ok ret s' →
      ret = 0 ∧
      (s'.readU64 (fData + PflOff.capital)).toNat = (s.readU64 (fData + PflOff.capital)).toNat + posPnl.toNat ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat = mI + mF ∧
      (s'.readU64 (dData + DexOff.totalCapital)).toNat +
        (s'.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s'.readU64 (dData + DexOff.totalResidual)).toNat =
      (s.readU64 (dData + DexOff.totalCapital)).toNat +
        (s.readU64 (dData + DexOff.totalInsurance)).toNat +
        (s.readU64 (dData + DexOff.totalResidual)).toNat ∧
      (KernelSpecs.SvmMktFrontingInv mData s → KernelSpecs.SvmMktFrontingInv mData s')) ∧
    (∀ (dData mData capDeb : UInt64) (s s' : SvmState),
      KernelSpecs.DexPtrValid dData → KernelSpecs.MktPtrValid mData →
      spansDisjoint dData DexOff.size mData MktOff.size →
      Program.creditMarketFromLoser dData mData capDeb s = .ok () s' →
      let mF1 := (s.readU64 (mData + MktOff.insFronted)).toNat
      let repay := min capDeb.toNat mF1
      (s'.readU64 (mData + MktOff.insFronted)).toNat + repay = mF1 ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat = (s.readU64 (mData + MktOff.insurance)).toNat + repay ∧
      (s'.readU64 (mData + MktOff.realizedPool)).toNat =
        (s.readU64 (mData + MktOff.realizedPool)).toNat + (capDeb.toNat - repay) ∧
      (s'.readU64 (mData + MktOff.insurance)).toNat + (s'.readU64 (mData + MktOff.insFronted)).toNat =
        (s.readU64 (mData + MktOff.insurance)).toNat + mF1 ∧
      (s'.readU64 (dData + DexOff.totalInsurance)).toNat + (s'.readU64 (dData + DexOff.totalResidual)).toNat =
        (s.readU64 (dData + DexOff.totalInsurance)).toNat + (s.readU64 (dData + DexOff.totalResidual)).toNat + capDeb.toNat ∧
      (KernelSpecs.SvmMktFrontingInv mData s → KernelSpecs.SvmMktFrontingInv mData s')) :=
  fronted_profit_reusable_across_markets

/-- **CONSTRUCTIVE GENESIS (0-Hypothesis Non-Vacuity of `ChainGlobalInv`)**:
    Constructs a concrete Mainnet-parameterized genesis chain satisfying `ChainGlobalInv`. -/
theorem mainnet_exists_chainGlobalInv_genesis (decimals allowFreeze : UInt8) :
    let c0 := genesisChain mainnetDeploymentFacts MAINNET_VAULT_BUMP decimals allowFreeze
    ChainGlobalInv mainnetDeploymentFacts c0 ∧
    (∃ d0, c0.accts MAINNET_DEX = some d0 ∧ isLiveDexAcct MAINNET_PERCOLATOR_PROG d0 ∧
      acctDexVaultBalance d0 = 0 ∧ acctDexFourBuckets d0 = 0) ∧
    (∃ v0, c0.accts MAINNET_VAULT_PDA = some v0 ∧ v0.isInitSplTokenV1 ∧ v0.splAmount = 0) :=
  exists_chainGlobalInv_genesis mainnetDeploymentFacts MAINNET_VAULT_BUMP decimals allowFreeze
    rfl (by decide)

/-- **CONSTRUCTIVE COMPILED `InitDex` GENESIS**:
    Executing compiled `Percolator.Program.dispatch` Op 0 (`initDex`) on a clean pre-genesis chain
    establishes `ChainGlobalInv mainnetDeploymentFacts` from scratch (eliminating vacuity). -/
theorem mainnet_initDex_establishes_chainGlobalInv
    (cPre : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (sPost : SvmState)
    (hCleanPre : ∀ k a, cPre.accts k = some a →
      ¬ isLiveMktAcct MAINNET_PERCOLATOR_PROG a ∧ ¬ isLiveInsAcct MAINNET_PERCOLATOR_PROG a)
    (hB : AgaveTxBounds cPre metas signers ix)
    (hOp0 : 12 ≤ ix.size ∧ byteArrayRead ix 0 = IxOp.initDex)
    (hPreFunded : byteArrayReadU64 ix 4 ≤ (cPre.acctOrEmpty MAINNET_VAULT_PDA).lamports)
    (hMetasLen : 6 ≤ metas.length)
    (hKey0 : (metas[0]'(by omega)).key = MAINNET_DEX)
    (hKey2 : (metas[2]'(by omega)).key = MAINNET_USDC_MINT)
    (hKey3 : (metas[3]'(by omega)).key = MAINNET_VAULT_PDA)
    (hRun : Program.dispatch ACC_MEM_LO (serializeTx cPre metas signers ix MAINNET_PERCOLATOR_PROG) = .ok () sPost) :
    let cPost := executeChainTxnWithCpi cPre MAINNET_PERCOLATOR_PROG Program.dispatch metas signers ix defaultCpiHandler
    ChainGlobalInv mainnetDeploymentFacts cPost ∧
    (∃ dPost, cPost.accts MAINNET_DEX = some dPost ∧ isLiveDexAcct MAINNET_PERCOLATOR_PROG dPost ∧
      acctDexQuoteMint dPost = MAINNET_USDC_MINT ∧ acctDexVaultPda dPost = MAINNET_VAULT_PDA ∧
      acctDexVaultBalance dPost = 0 ∧ acctDexFourBuckets dPost = 0 ∧
      acctDexNextMarketId dPost = 1 ∧ acctDexNextPortfolioId dPost = 1) ∧
    (∃ vPost, cPost.accts MAINNET_VAULT_PDA = some vPost ∧ vPost.isInitSplTokenV1 ∧
      vPost.splMint = MAINNET_USDC_MINT ∧ vPost.splOwner = MAINNET_VAULT_PDA ∧
      vPost.splAmount = 0 ∧ vPost.splDelegateOpt = 0) :=
  initDex_establishes_chainGlobalInv mainnetDeploymentFacts cPre metas signers ix sPost
    rfl hCleanPre hB hOp0 hPreFunded hMetasLen hKey0 hKey2 hKey3 hRun

/-! ===========================================================================
    SECTION 5: ZERO-HYPOTHESIS NON-VACUITY WITNESSES
    =========================================================================== -/

/-- **0-Hypothesis Mainnet Deployment Non-Vacuity Witness**:
    Confirms concrete PDA derivation, Ed25519 off-curve vault, on-curve owner, and distinct
    deployed PDA list all hold with ZERO hypotheses. -/
theorem mainnet_nonvacuous_deployment :
    let df := mainnetDeploymentFacts
    df.isDeployedExternalProg MAINNET_AMM_MATCHER_PROG ∧
    df.isDeployedExternalProg MAINNET_ORACLE_ADAPTER_PROG ∧
    df.isDeployedExternalProg MAINNET_REWARD_MODULE_PROG ∧
    df.isProtectedOwner MAINNET_BOUNTY_OWNER ∧
    df.deployedPdas.length = 5 ∧
    ConcreteIsOffCurvePda MAINNET_VAULT_PDA ∧
    ¬ ConcreteIsOffCurvePda MAINNET_BOUNTY_OWNER :=
  let h := mainnetDeploymentFacts_nonvacuous
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, mainnetVaultPdaIsOffCurve, mainnetBountyOwner_onCurve⟩

/-- **0-Hypothesis `CpiPolicyAgave` External Matcher Non-Vacuity Witness**:
    Confirms a concrete external matcher CPI handler exists that satisfies `CpiPolicyAgave`
    for `MAINNET_PERCOLATOR_PROG` (and mutates lamports + reallocs `+10,240 B` + passes
    `validateMatcherHeader` / `validateMatcherLeg` via `HandlerFramesC.concrete_succeeding_agave_matcher_witness`). -/
theorem mainnet_nonvacuous_agave_matcher_cpi :
    ∀ (execPrice fillQty : UInt64),
      CpiPolicyAgave MAINNET_PERCOLATOR_PROG
        (HandlerFramesC.agaveReallocLamportMatcherCpi execPrice fillQty) :=
  fun execPrice fillQty =>
    HandlerFramesC.agaveReallocLamportMatcherCpi_satisfies_cpiPolicyAgave
      MAINNET_PERCOLATOR_PROG execPrice fillQty

end Percolator.Verify.Composition
