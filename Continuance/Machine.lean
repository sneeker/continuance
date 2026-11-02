import Continuance.Execution

namespace Continuance

inductive CPSAction where
  | halted : CPSValue → CPSAction
  | stuck : CPSAction
  | next : CPSEnv → CPSExpr → CPSAction

def cpsAdvance (env : CPSEnv) (expr : CPSExpr) : CPSAction :=
  match expr with
  | .jump kont value =>
      match cpsAtomValue env kont, cpsAtomValue env value with
      | some .halt, some result => .halted result
      | some (.continuation parameter body captured), some result =>
          .next (.bind parameter result captured) body
      | _, _ => .stuck
  | .letVal name atom body =>
      match cpsAtomValue env atom with
      | some value => .next (.bind name value env) body
      | none => .stuck
  | .letAdd name left right body =>
      match cpsAtomValue env left, cpsAtomValue env right with
      | some (.nat leftValue), some (.nat rightValue) =>
          .next (.bind name (.nat (leftValue + rightValue)) env) body
      | _, _ => .stuck
  | .branchZero test yes no =>
      match cpsAtomValue env test with
      | some (.nat 0) => .next env yes
      | some (.nat (_ + 1)) => .next env no
      | _ => .stuck
  | .letFun name argument kont body next =>
      .next
        (.bind name (.closure argument kont body env) env) next
  | .letRecFun name argument kont body next =>
      .next
        (.bind name (.recClosure name argument kont body env) env) next
  | .apply fn argument kont =>
      match cpsAtomValue env fn, cpsAtomValue env argument,
          cpsAtomValue env kont with
      | some (.closure argName kontName body captured), some argValue,
          some kontValue =>
          .next
            (.bind argName argValue
              (.bind kontName kontValue captured)) body
      | some (.recClosure fnName argName kontName body captured),
          some argValue, some kontValue =>
          .next
            (.bind argName argValue
              (.bind fnName (.recClosure fnName argName kontName body captured)
                (.bind kontName kontValue captured))) body
      | _, _, _ => .stuck
  | .letCont name parameter body next =>
      .next
        (.bind name (.continuation parameter body env) env) next

abbrev CPSState := CPSEnv × CPSExpr

def CPSMachineStep (first last : CPSState) : Prop :=
  cpsAdvance first.1 first.2 = .next last.1 last.2

theorem cpsMachineStep_deterministic (left : CPSMachineStep first next)
    (right : CPSMachineStep first other) : next = other := by
  have equal := left.symm.trans right
  cases next
  cases other
  cases equal
  rfl

theorem cpsAdvance_invalid_jump (env : CPSEnv) (value : Nat) :
    cpsAdvance env (.jump (.int value) (.int 0)) = .stuck := rfl

theorem cpsAdvance_halt (env : CPSEnv) (value : Nat) :
    cpsAdvance env (.jump .halt (.int value)) = .halted (.nat value) := rfl


theorem cpsAdvance_eval (fuel : Nat) (env : CPSEnv) (expr : CPSExpr) :
    evalCPSResult (fuel + 1) env expr =
      match cpsAdvance env expr with
      | .halted value => .halted value
      | .stuck => .stuck
      | .next nextEnv nextExpr => evalCPSResult fuel nextEnv nextExpr := by
  cases expr <;> simp only [evalCPSResult, cpsAdvance]
  all_goals repeat' (split <;> simp_all)

def evalMachine : Nat → CPSEnv → CPSExpr → CPSResult
  | 0, _, _ => .exhausted
  | fuel + 1, env, expr =>
      match cpsAdvance env expr with
      | .halted value => .halted value
      | .stuck => .stuck
      | .next nextEnv nextExpr => evalMachine fuel nextEnv nextExpr

theorem evalMachine_eq (fuel : Nat) (env : CPSEnv) (expr : CPSExpr) :
    evalMachine fuel env expr = evalCPSResult fuel env expr := by
  induction fuel generalizing env expr with
  | zero => rfl
  | succ fuel ih =>
      rw [evalMachine, cpsAdvance_eval]
      cases cpsAdvance env expr <;> simp_all

theorem evalMachine_value (fuel : Nat) (env : CPSEnv) (expr : CPSExpr) :
    (evalMachine fuel env expr).value = evalCPS fuel env expr := by
  rw [evalMachine_eq, evalCPSResult_value]


def CPSTrace : Nat → CPSState → Prop
  | 0, _ => True
  | count + 1, state => ∃ next, CPSMachineStep state next ∧ CPSTrace count next

def CPSMachineDiverges (state : CPSState) : Prop := ∀ count, CPSTrace count state

theorem cpsTrace_iff_exhausted (count : Nat) (env : CPSEnv) (expr : CPSExpr) :
    CPSTrace count (env, expr) ↔ evalMachine count env expr = .exhausted := by
  induction count generalizing env expr with
  | zero => simp [CPSTrace, evalMachine]
  | succ count ih =>
      cases action : cpsAdvance env expr with
      | halted value => simp [CPSTrace, CPSMachineStep, evalMachine, action]
      | stuck => simp [CPSTrace, CPSMachineStep, evalMachine, action]
      | next nextEnv nextExpr =>
          simp only [CPSTrace, evalMachine, action]
          constructor
          · rintro ⟨⟨e, x⟩, step, trace⟩
            have equal : CPSAction.next nextEnv nextExpr = .next e x := by
              simpa [CPSMachineStep, action] using step
            cases equal
            exact (ih nextEnv nextExpr).mp trace
          · intro run
            exact ⟨(nextEnv, nextExpr), action, (ih nextEnv nextExpr).mpr run⟩

theorem cpsMachine_divergence_iff (env : CPSEnv) (expr : CPSExpr) :
    CPSMachineDiverges (env, expr) ↔ CPSDiverges env expr := by
  constructor
  · intro diverges fuel
    rw [← evalMachine_eq]
    exact (cpsTrace_iff_exhausted fuel env expr).mp (diverges fuel)
  · intro diverges fuel
    apply (cpsTrace_iff_exhausted fuel env expr).mpr
    rw [evalMachine_eq]
    exact diverges fuel

end Continuance
