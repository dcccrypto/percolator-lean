/-
  Percolator.Verify.ConjAssumption
  `conj_assumption`: close a goal with a conjunct of a local hypothesis, whatever the
  conjunction nesting (used on `svm_symexec` guard facts, whose `&&` chains vary per branch).
-/
import Lean

namespace Percolator.Verify.ConjAssumption

open Lean Meta Elab Tactic in
/-- Search the conjuncts of a hypothesis (up to depth `fuel`) for one defeq to `goal`. -/
def conjFind : Nat → Expr → Expr → Expr → MetaM (Option Expr)
  | 0, _, _, _ => return none
  | fuel + 1, goal, pf, ty => do
    let ty ← whnfR (← instantiateMVars ty)
    if ← isDefEq ty goal then return some pf
    if ty.isAppOfArity ``And 2 then
      let a := ty.appFn!.appArg!
      let b := ty.appArg!
      if let some r ← conjFind fuel goal (mkApp3 (mkConst ``And.left) a b pf) a then
        return some r
      return ← conjFind fuel goal (mkApp3 (mkConst ``And.right) a b pf) b
    return none

open Lean Meta Elab Tactic in
/-- Close the goal with a conjunct of a local hypothesis, whatever the conjunction nesting. -/
elab "conj_assumption" : tactic => withMainContext do
  let goal ← instantiateMVars (← getMainTarget)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    if let some pf ← conjFind 12 goal d.toExpr d.type then
      closeMainGoal `conj_assumption pf
      return
  throwError "conj_assumption: no conjunct matches {goal}"

end Percolator.Verify.ConjAssumption
