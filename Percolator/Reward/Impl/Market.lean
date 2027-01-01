import LeanSVM.Verify.DslPubkeyQuery
import Percolator.Reward.Records
import Percolator.Records

/-!
# Percolator.Reward.Impl.Market

What `Collect` and `StartEpoch` read of the market of a reward, and the address the market pays it to.
-/

namespace Percolator.Reward.Handlers

open LeanSVM LeanSVM.Input Percolator Percolator.Reward
open LeanSVM.Verify (Query)
open LeanSVM.Verify.DslPubkeyQuery

structure MarketRead where
  /-- What the market has accrued for this reward. Zero if the market is no longer this reward's. -/
  accrued : UInt64
  /-- The market is no longer this reward's, or it is resolved, every gain is claimed and everything it accrued is
      collected. -/
  over : Bool

open LeanSVM.Verify.Query in
/-- A market is this reward's if the config's Core owns it, it has the config's DEX and market number, and it pays
    `claim`. A closed or re-created market is not, so it is over, and nothing is asked of it. -/
@[inline] def marketRead {n l : Nat} (config market claim : Fin n) : Query (Fin n) l MarketRead := do
  let ours ← same (.owner market) (.field config Rec.Reward.percProgOff)
  let full := (← size market) == Percolator.Rec.Market.size
  let live ← branch (ours && full)
    (do
      let magic ← tag market (0 : UInt64)
      let sameDex ← same (.field market Percolator.Rec.Market.dexOff) (.field config Rec.Reward.dexOff)
      let id ← word market Percolator.Rec.Market.marketIdOff
      let mine ← word config Rec.Reward.marketIdOff
      let recipient ← same (.field market Percolator.Rec.Market.rewardRecipientOff) (.account claim)
      return magic == MAGIC_MARKET && sameDex && id == mine && recipient)
    (return false)
  let accrued ← branch live (word market Percolator.Rec.Market.rewardAccruedOff) (return 0)
  let status ← branch live (byte market Percolator.Rec.Market.statusOff) (return 0)
  let gains ← branch live (word market Percolator.Rec.Market.totalPosPnlOff) (return 0)
  return { accrued, over := !live || (status == STATUS_RESOLVED && gains == 0 && accrued == 0) }

end Percolator.Reward.Handlers
