import Continuance.Machine
import Continuance.Evaluator
import Continuance.Optimisation

namespace Continuance

def sourceCost : Nat → FConfig → Nat × FResult
  | 0, _ => (0, .exhausted)
  | fuel + 1, config =>
      match fAdvance config with
      | .stuck => (0, .stuck)
      | .returned value => (0, .returned value)
      | .next next =>
          let run := sourceCost fuel next
          (run.1 + 1, run.2)

def cpsCost : Nat → CPSEnv → CPSExpr → Nat × CPSResult
  | 0, _, _ => (0, .exhausted)
  | fuel + 1, env, expr =>
      match cpsAdvance env expr with
      | .stuck => (0, .stuck)
      | .halted value => (0, .halted value)
      | .next nextEnv nextExpr =>
          let run := cpsCost fuel nextEnv nextExpr
          (run.1 + 1, run.2)

theorem sourceCost_result (fuel : Nat) (config : FConfig) :
    (sourceCost fuel config).2 = runSource fuel config := by
  induction fuel generalizing config with
  | zero => rfl
  | succ fuel ih => cases action : fAdvance config <;> simp [sourceCost, runSource, action, ih]

theorem cpsCost_result (fuel : Nat) (env : CPSEnv) (expr : CPSExpr) :
    (cpsCost fuel env expr).2 = evalCPSResult fuel env expr := by
  rw [← evalMachine_eq]
  induction fuel generalizing env expr with
  | zero => rfl
  | succ fuel ih => cases action : cpsAdvance env expr <;> simp [cpsCost, evalMachine, action, ih]

theorem sourceCost_bound (fuel : Nat) (config : FConfig) : (sourceCost fuel config).1 ≤ fuel := by
  induction fuel generalizing config with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
      cases action : fAdvance config <;> simp [sourceCost, action]
      exact ih _

theorem cpsCost_bound (fuel : Nat) (env : CPSEnv) (expr : CPSExpr) : (cpsCost fuel env expr).1 ≤ fuel := by
  induction fuel generalizing env expr with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
      cases action : cpsAdvance env expr <;> simp [cpsCost, action]
      exact ih _ _

theorem sourceCost_trace (fuel : Nat) (config : FConfig) : FTrace (sourceCost fuel config).1 config := by
  induction fuel generalizing config with
  | zero => trivial
  | succ fuel ih =>
      cases action : fAdvance config with
      | stuck => simp [sourceCost, action, FTrace]
      | returned value => simp [sourceCost, action, FTrace]
      | next next =>
          simp only [sourceCost, action]
          exact ⟨next, fAdvance_step action, ih next⟩

theorem cpsCost_trace (fuel : Nat) (env : CPSEnv) (expr : CPSExpr) :
    CPSTrace (cpsCost fuel env expr).1 (env, expr) := by
  induction fuel generalizing env expr with
  | zero => trivial
  | succ fuel ih =>
      cases action : cpsAdvance env expr with
      | stuck => simp [cpsCost, action, CPSTrace]
      | halted value => simp [cpsCost, action, CPSTrace]
      | next nextEnv nextExpr =>
          simp only [cpsCost, action]
          exact ⟨(nextEnv, nextExpr), action, ih nextEnv nextExpr⟩

theorem cpsCost_guard (found : cpsAtomValue env atom = some (.nat value)) :
    cpsCost (fuel + 1) env (cpsGuard atom body) =
      ((cpsCost fuel env body).1 + 1, (cpsCost fuel env body).2) := by
  cases value <;> simp [cpsCost, cpsAdvance, cpsGuard, found]

theorem cpsCost_foldAddition (fuel : Nat) (env : CPSEnv) (expr : CPSExpr) :
    cpsCost fuel env (foldAddition expr) = cpsCost fuel env expr := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      cases expr with
      | letAdd name left right body => cases left <;> cases right <;> rfl
      | _ => rfl

end Continuance
