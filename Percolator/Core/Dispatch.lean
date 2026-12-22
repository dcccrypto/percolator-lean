import Percolator.Core.SimpleOps
import Percolator.Core.VaultOps
import Percolator.Core.TradeAndLiqOps
import Percolator.Core.Impl.TradeDsl
import Percolator.Core.Impl.TradeMatcherDsl

namespace Percolator.Core

open LeanSVM LeanSVM.Input

/-- Route live opcodes to the migrated Core handlers.
    Retired opcodes (1, 3, 15, 18, 20) and unassigned opcodes (26–255)
    reach the invalid-instruction fallback. -/
def dispatch (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  if op == IxOp.initDex then
    SimpleOps.handleInitDex input
  else if op == IxOp.createMarket then
    SimpleOps.handleCreateMarket input
  else if op == IxOp.updateOracle then
    SimpleOps.handleUpdateOracle input
  else if op == IxOp.initPortfolio then
    SimpleOps.handleInitPortfolio input
  else if op == IxOp.depositCollateral then
    VaultOps.handleDepositCollateral input
  else if op == IxOp.withdrawCollateral then
    VaultOps.handleWithdrawCollateral input
  else if op == IxOp.depositInsurance then
    VaultOps.handleDepositInsurance input
  else if op == IxOp.withdrawInsurance then
    VaultOps.handleWithdrawInsurance input
  else if op == IxOp.refreshLeg then
    Impl.handleRefreshLegDsl input
  else if op == IxOp.trade then
    Impl.handleTradeDsl input
  else if op == IxOp.liquidate then
    TradeAndLiqOps.handleLiquidate input
  else if op == IxOp.clearDeadLeg then
    TradeAndLiqOps.handleClearDeadLeg input
  else if op == IxOp.startWindDown then
    SimpleOps.handleStartWindDown input
  else if op == IxOp.resolveMarket then
    SimpleOps.handleResolveMarket input
  else if op == IxOp.claimResolved then
    TradeAndLiqOps.handleClaimResolved input
  else if op == IxOp.closeAccount then
    SimpleOps.handleCloseAccount input
  else if op == IxOp.claimReward then
    VaultOps.handleClaimReward input
  else if op == IxOp.setPortfolioMatcher then
    SimpleOps.handleSetPortfolioMatcher input
  else if op == IxOp.tradeWithMatcher then
    Impl.tradeWithMatcherEntry input
  else if op == IxOp.depositBuffer then
    VaultOps.handleDepositBuffer input
  else if op == IxOp.withdrawBuffer then
    VaultOps.handleWithdrawBuffer input
  else SolanaM.fail PErr.invalidInstruction

/-- Run the Core program with the LeanSVM entrypoint ABI. -/
def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState :=
  SolanaM.runEntry (dispatch input) s

end Percolator.Core
