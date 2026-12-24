import Percolator.Records

/-!
# Core records of the rewritten Core, under the offset names our add-ons use

Generated from `Percolator/Records.lean` of the pin. A field that the rewritten Core no longer has is NOT here on purpose:
code that read it must be thought through again, not pointed at other bytes.
-/
namespace Percolator

namespace DexOff
  abbrev size : UInt64 := Rec.Dex.size
  abbrev magic : UInt64 := 0
  abbrev vaultBump : UInt64 := Rec.Dex.vaultBumpOff
  abbrev decimals : UInt64 := Rec.Dex.decimalsOff
  abbrev allowFreeze : UInt64 := Rec.Dex.allowFreezeOff
  abbrev quoteMint : UInt64 := Rec.Dex.quoteMintOff
  abbrev vaultPda : UInt64 := Rec.Dex.vaultPdaOff
  abbrev nextMarketId : UInt64 := Rec.Dex.nextMarketIdOff
end DexOff

namespace MktOff
  abbrev size : UInt64 := Rec.Market.size
  abbrev magic : UInt64 := 0
  abbrev status : UInt64 := Rec.Market.statusOff
  abbrev maxFrontBps : UInt64 := Rec.Market.maxFrontBpsOff
  abbrev marketId : UInt64 := Rec.Market.marketIdOff
  abbrev dex : UInt64 := Rec.Market.dexOff
  abbrev oracleAuth : UInt64 := Rec.Market.oracleAuthOff
  abbrev markPrice : UInt64 := Rec.Market.markPriceOff
  abbrev lastOracleSlot : UInt64 := Rec.Market.lastOracleSlotOff
  abbrev maxStaleness : UInt64 := Rec.Market.maxStalenessOff
  abbrev imBps : UInt64 := Rec.Market.imBpsOff
  abbrev mmBps : UInt64 := Rec.Market.mmBpsOff
  abbrev liqFeeBps : UInt64 := Rec.Market.liqFeeBpsOff
  abbrev tradeFeeBps : UInt64 := Rec.Market.tradeFeeBpsOff
  abbrev maxMoveBps : UInt64 := Rec.Market.maxMoveBpsOff
  abbrev maxOi : UInt64 := Rec.Market.maxOiOff
  abbrev realizedPool : UInt64 := Rec.Market.realizedPoolOff
  abbrev insurance : UInt64 := Rec.Market.insuranceOff
  abbrev totalPosPnl : UInt64 := Rec.Market.totalPosPnlOff
  abbrev oiLong : UInt64 := Rec.Market.oiLongOff
  abbrev oiShort : UInt64 := Rec.Market.oiShortOff
  abbrev rawBasisLong : UInt64 := Rec.Market.rawBasisLongOff
  abbrev rawBasisShort : UInt64 := Rec.Market.rawBasisShortOff
  abbrev kLong : UInt64 := Rec.Market.kLongOff
  abbrev kShort : UInt64 := Rec.Market.kShortOff
  abbrev resolvedNum : UInt64 := Rec.Market.resolvedNumOff
  abbrev resolvedDen : UInt64 := Rec.Market.resolvedDenOff
  abbrev activeLegs : UInt64 := Rec.Market.activeLegsOff
  abbrev minMm : UInt64 := Rec.Market.minMmOff
  abbrev rewardAccrued : UInt64 := Rec.Market.rewardAccruedOff
  abbrev rewardRecipient : UInt64 := Rec.Market.rewardRecipientOff
  abbrev fundingCfg : UInt64 := Rec.Market.fundingCfgOff
  abbrev premiumEwma : UInt64 := Rec.Market.premiumEwmaOff
  abbrev insFronted : UInt64 := Rec.Market.insFrontedOff
  abbrev insuranceAuth : UInt64 := Rec.Market.insuranceAuthOff
  abbrev buffer : UInt64 := Rec.Market.bufferOff
  abbrev bufferAuth : UInt64 := Rec.Market.bufferAuthOff
  abbrev rentTo : UInt64 := Rec.Market.rentToOff  -- new
end MktOff

namespace PflOff
  abbrev headerSize : UInt64 := Rec.Portfolio.size
  abbrev legStride : UInt64 := Rec.Leg.size
  abbrev size : UInt64 := Rec.Portfolio.accountSize
  abbrev magic : UInt64 := 0
  abbrev totalLockedMm : UInt64 := Rec.Portfolio.totalLockedMmOff
  abbrev dex : UInt64 := Rec.Portfolio.dexOff
  abbrev owner : UInt64 := Rec.Portfolio.ownerOff
  abbrev capital : UInt64 := Rec.Portfolio.capitalOff
  abbrev totalMm : UInt64 := Rec.Portfolio.totalMmOff
  abbrev totalIm : UInt64 := Rec.Portfolio.totalImOff
  abbrev matcherCtx : UInt64 := Rec.Portfolio.matcherCtxOff
end PflOff

namespace LegOff
  abbrev size : UInt64 := Rec.Leg.size
  abbrev active : UInt64 := Rec.Leg.activeOff
  abbrev side : UInt64 := Rec.Leg.sideOff
  abbrev marketId : UInt64 := Rec.Leg.marketIdOff
  abbrev market : UInt64 := Rec.Leg.marketOff
  abbrev rawBasis : UInt64 := Rec.Leg.rawBasisOff
  abbrev entryK : UInt64 := Rec.Leg.entryKOff
  abbrev posPnl : UInt64 := Rec.Leg.posPnlOff
  abbrev cachedMm : UInt64 := Rec.Leg.cachedMmOff
  abbrev cachedIm : UInt64 := Rec.Leg.cachedImOff
  abbrev lockedMm : UInt64 := Rec.Leg.lockedMmOff
end LegOff

/-! The classic SPL Token program. -/
def SPL_TOK_W0 : UInt64 := 0x93A165D7E1F6DD06
def SPL_TOK_W1 : UInt64 := 0xAC79EBCE46E1CBD9
def SPL_TOK_W2 : UInt64 := 0x91375B5FED85B41C
def SPL_TOK_W3 : UInt64 := 0xA900FF7E85F58C3A

end Percolator
