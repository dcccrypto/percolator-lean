import Percolator.Core.Impl.AdminOpsDsl

/-!
# Percolator.Core.Impl.InitOpsDsl

Declarative `#128` DSL (`VerifiedHandlerEv`, `DeclEvent.silent`, `DslArith`)
specifications compiled directly into `Percolator.Core`:
- `initDexCheckHandler` + `initDexWriteHandler` (Op 0 `IxOp.initDex`)
- `createMarketValidateHandler` + `createMarketInitHandler` (Op 2 `IxOp.createMarket`)
-/
namespace Percolator.Core.Impl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.DslEvent LeanSVM.Verify.DslArith
open Percolator

/-- 6-slot account tuple adapter for `Fin 6` handlers. -/
@[inline] def slot6 (a0 a1 a2 a3 a4 a5 : AccountView) : Fin 6 → AccountView
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3 | ⟨4, _⟩ => a4 | ⟨5, _⟩ => a5

/-- Shared `AccountSpec` for a writable account (non-program-owned allowed, e.g. PDA). -/
@[inline] def writableSpec {ι : Type} : AccountSpec ι :=
  { writable := true }

/-- Shared `AccountSpec` for a fresh (uninitialized, magic = 0) program-owned account. -/
@[inline] def freshAccountSpec {ι : Type} (sz : UInt64) : AccountSpec ι :=
  { writable := true
    owner    := .program
    minSize  := sz
    tag      := some (0, 0)
    errTag   := Err.accountAlreadyInitialized }

/-- Checked `u64` addition in `Scalar` using only `Scalar.require` (no `LeanSVM.Verify` dep). -/
@[inline] def checkedAddScalar (a b err : UInt64) : Scalar UInt64 := do
  let s := a + b
  Scalar.require (s >= a) err
  Pure.pure s

/-- Optional instruction `u64` read at `off`: returns `0` when `ix.len < off + 8`. -/
@[inline] def optArgU64 {ι : Type} {l : Nat} (off : UInt64) : Query ι l UInt64 :=
  ⟨fun p => if p.ix.len >= off + 8 then loadU64 p.ix.ptr off else pure 0,
   fun x => .ok (if UInt64.ofNat x.ix.size >= off + 8 then byteArrayReadU64 x.ix off.toNat else 0),
   fun x => x.ix.size < 2 ^ 64 ∧ off.toNat + 8 < 2 ^ 64,
   fun {x _ _} h fit => by
     rw [h.ixLen]
     by_cases hGe : (UInt64.ofNat x.ix.size ≥ off + 8)
     · simp only [hGe, ↓reduceIte]
       have hN := UInt64.le_iff_toNat_le.mp hGe
       rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit.1,
         UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt fit.2] at hN
       exact h.argAt off hN
     · simp only [hGe, ↓reduceIte]
       rfl⟩

/-- Optional instruction pubkey bitwise-OR (`w0 ||| w1 ||| w2 ||| w3`) at `off`: returns `0`
    when `ix.len < off + 32` (scalar join value for lowering certification). -/
@[inline] def optArgPubkeyOr {ι : Type} {l : Nat} (off : UInt64) : Query ι l UInt64 :=
  ⟨fun p => if p.ix.len >= off + 32 then do
      let w0 ← loadU64 p.ix.ptr off
      let w1 ← loadU64 p.ix.ptr (off + 8)
      let w2 ← loadU64 p.ix.ptr (off + 16)
      let w3 ← loadU64 p.ix.ptr (off + 24)
      pure (w0 ||| w1 ||| w2 ||| w3)
    else pure 0,
   fun x => .ok (if UInt64.ofNat x.ix.size >= off + 32 then
      byteArrayReadU64 x.ix off.toNat ||| byteArrayReadU64 x.ix (off + 8).toNat |||
      byteArrayReadU64 x.ix (off + 16).toNat ||| byteArrayReadU64 x.ix (off + 24).toNat
    else 0),
   fun x => x.ix.size < 2 ^ 64 ∧ off.toNat + 32 < 2 ^ 64,
   fun {x _ _} h fit => by
     rw [h.ixLen]
     by_cases hGe : (UInt64.ofNat x.ix.size ≥ off + 32)
     · simp only [hGe, ↓reduceIte]
       have hN := UInt64.le_iff_toNat_le.mp hGe
       rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fit.1,
         UInt64.toNat_add, show (32 : UInt64).toNat = 32 from rfl, Nat.mod_eq_of_lt fit.2] at hN
       have hO : ∀ k : UInt64, k.toNat ≤ 24 → (off + k).toNat + 8 ≤ x.ix.size := fun k hk => by
         rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
         omega
       exact (bind_ok_iff ..).mpr ⟨_, _, h.argAt off (by omega),
         (bind_ok_iff ..).mpr ⟨_, _, h.argAt (off + 8) (hO 8 (by decide)),
         (bind_ok_iff ..).mpr ⟨_, _, h.argAt (off + 16) (hO 16 (by decide)),
         (bind_ok_iff ..).mpr ⟨_, _, h.argAt (off + 24) (hO 24 (by decide)), rfl⟩⟩⟩⟩
     · simp only [hGe, ↓reduceIte]
       rfl⟩

/-! ### Op 0 (`IxOp.initDex`): Validation + Genesis Dex Write -/

/-- Pure check that `k` is canonical SPL Token (`Tokenkeg...`) or Token-2022 (`TokenzQd...`). -/
@[inline] def isCanonicalTokenProg (k : Pubkey) : Bool :=
  (k.w0 == CPI.TOKEN_PROG_W0 && k.w1 == CPI.TOKEN_PROG_W1 &&
   k.w2 == CPI.TOKEN_PROG_W2 && k.w3 == CPI.TOKEN_PROG_W3) ||
  (k.w0 == CPI.TOKEN_2022_W0 && k.w1 == CPI.TOKEN_2022_W1 &&
   k.w2 == CPI.TOKEN_2022_W2 && k.w3 == CPI.TOKEN_2022_W3)

/-- Op 0 (`IxOp.initDex`) declarative account & parameter validation across
    `(dex, admin, mint, vaultPda, tokProg, sysProg)`. -/
@[inline] def initDexCheckHandler :
    VerifiedHandlerEv (Fin 6) 12 (Pubkey × Pubkey × UInt8 × UInt64) Unit where
  target := 0
  specs  := [(0, freshAccountSpec Dex.size), (1, signerSpec), (3, writableSpec)]
  read   := do
    Query.check ((← Query.size 0) == Dex.size) Err.invalidAccountData
    Query.check (!(← Query.signer 3)) PErr.invalidParams
    let tokKey ← readKey 4
    let sysKey ← readKey 5
    let hdr ← Query.arg 0
    let rent ← Query.arg 4
    Query.pure (tokKey, sysKey, ((hdr >>> 24) &&& 0xFF).toUInt8, rent)
  compute := fun (tokKey, sysKey, allowFreeze, rentLamports) _ => do
    Scalar.require (isCanonicalTokenProg tokKey) PErr.invalidTokenProg
    Scalar.require ((sysKey.w0 ||| sysKey.w1 ||| sysKey.w2 ||| sysKey.w3) == 0) PErr.invalidSysProg
    Scalar.require (allowFreeze <= 1 && rentLamports >= 2_039_280) PErr.invalidParams
  fields := fun _ _ _ => LeanSVM.Writes.nil

/-- Op 0 (`IxOp.initDex`) declarative 17-word genesis initialization of `Dex` (0..136 B). -/
@[inline] def initDexWriteHandler :
    VerifiedHandlerEv (Fin 6) 12 (UInt64 × Pubkey × Pubkey) Unit where
  target := 0
  specs  := []
  read   := do
    let hdr ← Query.arg 0
    let mintKey ← readKey 2
    let vaultKey ← readKey 3
    Query.pure (hdr, mintKey, vaultKey)
  compute := fun _ _ => Pure.pure ()
  fields := fun (hdr, mintKey, vaultKey) _ _ =>
    let vaultBump := (hdr >>> 8) &&& 0xFF
    let decimals := (hdr >>> 16) &&& 0xFF
    let allowFreeze := (hdr >>> 24) &&& 0xFF
    let w0 := MAGIC_DEX.toUInt64 ||| (vaultBump <<< 40) ||| (decimals <<< 48) ||| (allowFreeze <<< 56)
    LeanSVM.Writes.nil
      |>.put 128 0 |>.put 120 0 |>.put 112 0 |>.put 104 0 |>.put 96 0 |>.put 88 0 |>.put 80 0
      |>.put Dex.nextMarketIdOff 1
      |>.put (Dex.vaultPdaOff + 24) vaultKey.w3 |>.put (Dex.vaultPdaOff + 16) vaultKey.w2
      |>.put (Dex.vaultPdaOff + 8) vaultKey.w1 |>.put Dex.vaultPdaOff vaultKey.w0
      |>.put (Dex.quoteMintOff + 24) mintKey.w3 |>.put (Dex.quoteMintOff + 16) mintKey.w2
      |>.put (Dex.quoteMintOff + 8) mintKey.w1 |>.put Dex.quoteMintOff mintKey.w0
      |>.put Dex.magicOff w0

/-! ### Op 2 (`IxOp.createMarket`): Risk Validation + Dex Bump & Genesis Market Write -/

/-- Decoded inputs for Op 2 (`IxOp.createMarket`) validation stage. -/
abbrev CreateMktValRead :=
  (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) ×
  (UInt64 × UInt64 × UInt64 × UInt64) ×
  (UInt64 × UInt64 × UInt64 × UInt64)

/-- Pure `Scalar` risk-parameter & notional validation for Op 2 (`IxOp.createMarket`). -/
def createMarketValidateCompute : CreateMktValRead → UInt64 → Scalar UInt64
  | ((initPrice, imBps, mmBps, liqFeeBps, tradeFeeBps),
     (maxMoveBps, maxOi, maxStaleness, minMm),
     (fundingCfg, maxFrontBps, mid, rewKeyOr)), _ => do
    Scalar.require (minMm > 0) PErr.invalidParams
    Scalar.require (maxFrontBps <= BPS_DEN) PErr.invalidParams
    Scalar.require (tradeFeeBps == 0 || rewKeyOr != 0) PErr.invalidParams
    Scalar.require (initPrice > 0 && initPrice <= MAX_PRICE) PErr.invalidParams
    Scalar.require (maxStaleness >= 1 && maxStaleness <= MAX_STALENESS) PErr.invalidParams
    Scalar.require (mmBps > 0 && mmBps < imBps && imBps <= BPS_DEN) PErr.invalidParams
    Scalar.require (liqFeeBps <= mmBps && maxMoveBps <= 1500) PErr.invalidParams
    let k5MoveBps := 5 * maxMoveBps + (maxMoveBps * maxMoveBps * 12 + 9999) / 10000
    let liqAtP5 := liqFeeBps + (liqFeeBps * k5MoveBps + 9999) / 10000
    let sumK5 ← checkedAddScalar k5MoveBps liqAtP5 Err.arithmeticOverflow
    let sumMm ← checkedAddScalar mmBps maxMoveBps Err.arithmeticOverflow
    Scalar.require (sumK5 <= mmBps && sumMm <= imBps) PErr.invalidParams
    Scalar.require (tradeFeeBps <= 1000 && maxOi > 0 && maxOi <= MAX_OI) PErr.invalidParams
    let maxFundBps := (fundingCfg >>> 32) &&& 0xFFFF
    Scalar.require (fundingCfg == 0 || (maxFundBps >= 1 && maxFundBps <= MAX_FUND_8H_BPS)) PErr.invalidParams
    let initNot ← mulDivCeil maxOi initPrice POS_SCALE
    Scalar.require (initNot <= MAX_MKT_NOTIONAL) PErr.invalidParams
    checkedAddScalar mid 1 Err.arithmeticOverflow

/-- Op 2 (`IxOp.createMarket`) stage 1: validate `dex`, fresh `mkt`, `quoteMint`, all risk
    parameters, and increment `dex.nextMarketId`. -/
@[inline] def createMarketValidateHandler :
    VerifiedHandlerEv (Fin 4) 81 CreateMktValRead UInt64 where
  target := 0
  specs  := [(0, adminDexSpec), (1, freshAccountSpec Market.size)]
  read   := do
    Query.check ((← Query.size 0) == Dex.size) Err.invalidAccountData
    Query.check ((← Query.size 1) == Market.size) Err.invalidAccountData
    Query.check (← Query.same (.field 0 Dex.quoteMintOff) (.account 2)) PErr.mintMismatch
    let p1 ← Query.pure (← Query.arg 1, ← Query.arg 9, ← Query.arg 17, ← Query.arg 25, ← Query.arg 33)
    let p2 ← Query.pure (← Query.arg 41, ← Query.arg 49, ← Query.arg 65, ← Query.arg 73)
    let fundingCfg ← optArgU64 113
    let mfWord ← optArgU64 115
    let maxFrontBps : UInt64 := (mfWord >>> 48) &&& 0xFFFF
    let mid ← Query.word 0 Dex.nextMarketIdOff
    let rewKeyOr ← optArgPubkeyOr 81
    Query.pure (p1, p2, (fundingCfg, maxFrontBps, mid, rewKeyOr))
  compute := createMarketValidateCompute
  fields  := fun _ _ nextMid =>
    LeanSVM.Writes.nil |>.put Dex.nextMarketIdOff nextMid

/-- Decoded inputs for Op 2 (`IxOp.createMarket`) stage 2 (genesis `Market` writes). -/
abbrev CreateMktInitRead :=
  (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) ×
  (UInt64 × UInt64 × UInt64 × UInt64) ×
  (UInt64 × UInt64 × UInt64) ×
  (Pubkey × Pubkey)

/-- Op 2 (`IxOp.createMarket`) stage 2: declarative 58-word genesis initialization of `Market`
    (0..464 B) with clock slot from `Kernels.getClockSlot`. Optional pubkeys are copied after. -/
@[inline] def createMarketInitHandler :
    VerifiedHandlerEv (Fin 4) 81 CreateMktInitRead Unit where
  target := 1
  specs  := []
  read   := do
    let p1 ← Query.pure (← Query.arg 1, ← Query.arg 9, ← Query.arg 17, ← Query.arg 25, ← Query.arg 33)
    let p2 ← Query.pure (← Query.arg 41, ← Query.arg 49, ← Query.arg 65, ← Query.arg 73)
    let fundingCfg ← optArgU64 113
    let mfWord ← optArgU64 115
    let maxFrontBps : UInt64 := (mfWord >>> 48) &&& 0xFFFF
    let nextMid ← Query.word 0 Dex.nextMarketIdOff
    let dexKey ← readKey 0
    let oracleKey ← readKey 3
    Query.pure (p1, p2, (fundingCfg, maxFrontBps, nextMid - 1), (dexKey, oracleKey))
  compute := fun (_, _, (_, maxFrontBps, _), _) _ =>
    Scalar.require (maxFrontBps <= BPS_DEN) PErr.invalidParams
  fields := fun ((initPrice, imBps, mmBps, liqFeeBps, tradeFeeBps),
      (maxMoveBps, maxOi, maxStaleness, minMm),
      (fundingCfg, maxFrontBps, mid), (dexKey, oracleKey)) curSlot _ =>
    let w0 := MAGIC_MARKET.toUInt64 ||| (STATUS_ACTIVE.toUInt64 <<< 32) ||| (maxFrontBps <<< 48)
    LeanSVM.Writes.nil
      |>.put 456 0 |>.put 448 0 |>.put 440 0 |>.put 432 0 |>.put 424 0 |>.put 416 0 |>.put 408 0
      |>.put 400 0 |>.put 392 0 |>.put 384 0 |>.put 376 0 |>.put 368 0 |>.put 360 0
      |>.put Market.premiumEwmaOff PREM_ZERO |>.put Market.fundingCfgOff fundingCfg
      |>.put 336 0 |>.put 328 0 |>.put 320 0 |>.put 312 0
      |>.put 304 0 |>.put Market.minMmOff minMm
      |>.put 288 0 |>.put 280 0 |>.put 272 0
      |>.put Market.kShortOff K_ZERO |>.put Market.kLongOff K_ZERO
      |>.put Market.adlShortOff ADL_ONE |>.put Market.adlLongOff ADL_ONE
      |>.put 232 0 |>.put 224 0 |>.put 216 0 |>.put 208 0
      |>.put 200 0 |>.put 192 0 |>.put 184 0 |>.put 176 0
      |>.put Market.maxOiOff maxOi |>.put Market.maxMoveBpsOff maxMoveBps
      |>.put Market.tradeFeeBpsOff tradeFeeBps |>.put Market.liqFeeBpsOff liqFeeBps
      |>.put Market.mmBpsOff mmBps |>.put Market.imBpsOff imBps
      |>.put 120 0 |>.put Market.maxStalenessOff maxStaleness
      |>.put 104 0 |>.put 96 0
      |>.put Market.lastOracleSlotOff curSlot |>.put Market.markPriceOff initPrice
      |>.put 72 oracleKey.w3 |>.put 64 oracleKey.w2 |>.put 56 oracleKey.w1 |>.put 48 oracleKey.w0
      |>.put 40 dexKey.w3 |>.put 32 dexKey.w2 |>.put 24 dexKey.w1 |>.put 16 dexKey.w0
      |>.put Market.marketIdOff mid |>.put Market.magicOff w0

end Percolator.Core.Impl
