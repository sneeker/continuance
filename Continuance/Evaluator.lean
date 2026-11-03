import Continuance.Completion

namespace Continuance

inductive FResult where
  | exhausted
  | stuck
  | returned : FValue → FResult

inductive FAction where
  | stuck
  | returned : FValue → FAction
  | next : FConfig → FAction

def fAdvance (config : FConfig) : FAction :=
  match config.control with
  | .eval expr =>
      match expr with
      | .int value => .next ⟨.ret (.nat value), config.env, config.kont⟩
      | .var index =>
          match fLookup config.env index with
          | none => .stuck
          | some value => .next ⟨.ret value, config.env, config.kont⟩
      | .add left right => .next ⟨.eval left, config.env, .addLeft right config.env :: config.kont⟩
      | .letE bound body => .next ⟨.eval bound, config.env, .bindBody body config.env :: config.kont⟩
      | .ifZero test yes no => .next ⟨.eval test, config.env, .branch yes no config.env :: config.kont⟩
      | .lam body => .next ⟨.ret (.closure body config.env), config.env, config.kont⟩
      | .app fn arg => .next ⟨.eval fn, config.env, .appFunction arg config.env :: config.kont⟩
      | .letRec fn body => .next ⟨.eval body, .cons (.recClosure fn config.env) config.env,
          .restore config.env :: config.kont⟩
  | .ret value =>
      match config.kont with
      | [] => .returned value
      | frame :: rest =>
          match frame, value with
          | .addLeft right saved, .nat number =>
              .next ⟨.eval right, saved, .addRight number :: rest⟩
          | .addRight left, .nat right => .next ⟨.ret (.nat (left + right)), config.env, rest⟩
          | .bindBody body saved, value =>
              .next ⟨.eval body, .cons value saved, .restore saved :: rest⟩
          | .restore saved, value => .next ⟨.ret value, saved, rest⟩
          | .branch yes no saved, .nat number =>
              if number = 0 then .next ⟨.eval yes, saved, rest⟩ else .next ⟨.eval no, saved, rest⟩
          | .appFunction arg saved, fn => .next ⟨.eval arg, saved, .appArgument fn saved :: rest⟩
          | .appArgument (.closure body captured) saved, argument =>
              .next ⟨.eval body, .cons argument captured, .restore saved :: rest⟩
          | .appArgument (.recClosure body captured) saved, argument =>
              .next ⟨.eval body, .cons argument (.cons (.recClosure body captured) captured),
                .restore saved :: rest⟩
          | _, _ => .stuck

def runSource : Nat → FConfig → FResult
  | 0, _ => .exhausted
  | fuel + 1, config =>
      match fAdvance config with
      | .stuck => .stuck
      | .returned value => .returned value
      | .next next => runSource fuel next

def evalSource (fuel : Nat) (env : FEnv) (expr : FExpr) : FResult :=
  runSource fuel ⟨.eval expr, env, []⟩

theorem evalSource_zero (env : FEnv) (expr : FExpr) : evalSource 0 env expr = .exhausted := rfl

theorem evalSource_invalid_application : evalSource 6 .nil (.app (.int 0) (.int 1)) = .stuck := rfl

theorem evalSource_identity : evalSource 12 .nil (.app (.lam (.var 0)) (.int 7)) = .returned (.nat 7) := rfl

end Continuance
