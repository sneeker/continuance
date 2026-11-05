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


theorem fAdvance_of_step (step : FStep first next) : fAdvance first = .next next := by
  cases step <;> simp_all [fAdvance]

theorem fAdvance_step (action : fAdvance first = .next next) : FStep first next := by
  cases first with
  | mk control env kont =>
    cases control with
    | eval expr =>
        cases expr <;> simp only [fAdvance] at action
        all_goals repeat' split at action
        all_goals cases action
        all_goals constructor <;> assumption
    | ret value =>
        cases kont with
        | nil => cases action
        | cons frame rest =>
            cases frame <;> simp only [fAdvance] at action
            all_goals repeat' split at action
            all_goals first | contradiction | skip
            all_goals try simp_all only
            all_goals cases action
            all_goals constructor <;> assumption

theorem fAdvance_returned (action : fAdvance config = .returned value) :
    ∃ env, config = ⟨.ret value, env, []⟩ := by
  cases config with
  | mk control env kont =>
    cases control with
    | eval expr =>
        cases expr <;> simp only [fAdvance] at action
        all_goals repeat' split at action
        all_goals cases action
    | ret returned =>
        cases kont with
        | nil => cases action; exact ⟨env, rfl⟩
        | cons frame rest =>
            cases frame <;> simp only [fAdvance] at action
            all_goals repeat' split at action
            all_goals cases action

theorem runSource_prefix (steps : FSteps first last) (runs : runSource fuel last = outcome) :
    ∃ enough, runSource enough first = outcome := by
  induction steps with
  | refl => exact ⟨fuel, runs⟩
  | tail step rest ih =>
      obtain ⟨enough, evaluation⟩ := ih runs
      exact ⟨enough + 1, by simpa [runSource, fAdvance_of_step step] using evaluation⟩

theorem runSource_return_sound (fuel : Nat) (runs : runSource fuel config = .returned value) :
    FTerminates config value := by
  induction fuel generalizing config with
  | zero => cases runs
  | succ fuel ih =>
      cases action : fAdvance config with
      | stuck => simp [runSource, action] at runs
      | returned result =>
          have equal : result = value := by simpa [runSource, action] using runs
          subst result
          obtain ⟨env, rfl⟩ := fAdvance_returned action
          exact ⟨env, .refl _⟩
      | next next =>
          obtain ⟨env, steps⟩ := ih (config := next) (by simpa [runSource, action] using runs)
          exact ⟨env, .tail (fAdvance_step action) steps⟩

theorem evalSource_return_iff (env : FEnv) (expr : FExpr) (value : FValue) :
    (∃ fuel, evalSource fuel env expr = .returned value) ↔ FEval env expr value := by
  constructor
  · rintro ⟨fuel, runs⟩
    exact (fmachine_termination_iff env expr value).mp (runSource_return_sound fuel runs)
  · intro evaluation
    exact runSource_prefix (feval_steps evaluation []) (show runSource 1 ⟨.ret value, env, []⟩ = .returned value from rfl)

theorem fAdvance_stuck (action : fAdvance config = .stuck) :
    FNormal config ∧ ¬ ∃ value env, config = ⟨.ret value, env, []⟩ := by
  constructor
  · rintro ⟨next, step⟩
    have incompatible := fAdvance_of_step step
    rw [action] at incompatible
    cases incompatible
  · rintro ⟨value, env, rfl⟩
    cases action

theorem runSource_stuck_sound (fuel : Nat) (runs : runSource fuel config = .stuck) :
    FStuck config := by
  induction fuel generalizing config with
  | zero => cases runs
  | succ fuel ih =>
      cases action : fAdvance config with
      | stuck =>
          obtain ⟨normal, notReturned⟩ := fAdvance_stuck action
          exact ⟨config, .refl _, normal, notReturned⟩
      | returned value => simp [runSource, action] at runs
      | next next =>
          obtain ⟨last, steps, normal, notReturned⟩ :=
            ih (config := next) (by simpa [runSource, action] using runs)
          exact ⟨last, .tail (fAdvance_step action) steps, normal, notReturned⟩

theorem runSource_stuck_iff (config : FConfig) :
    (∃ fuel, runSource fuel config = .stuck) ↔ FStuck config := by
  constructor
  · rintro ⟨fuel, runs⟩
    exact runSource_stuck_sound fuel runs
  · rintro ⟨last, steps, normal, notReturned⟩
    have stopped : fAdvance last = .stuck := by
      cases action : fAdvance last with
      | stuck => rfl
      | returned value =>
          obtain ⟨env, equal⟩ := fAdvance_returned action
          exact False.elim (notReturned ⟨value, env, equal⟩)
      | next next => exact False.elim (normal ⟨next, fAdvance_step action⟩)
    exact runSource_prefix steps (show runSource 1 last = .stuck by simp [runSource, stopped])

theorem evalSource_divergence_iff (env : FEnv) (expr : FExpr) :
    (∀ fuel, evalSource fuel env expr = .exhausted) ↔ FDiverges ⟨.eval expr, env, []⟩ := by
  rw [fdiverges_iff_no_result_and_not_stuck]
  constructor
  · intro exhausted
    constructor
    · rintro ⟨value, evaluation⟩
      obtain ⟨fuel, runs⟩ := (evalSource_return_iff env expr value).mpr evaluation
      rw [exhausted fuel] at runs
      cases runs
    · intro stuck
      obtain ⟨fuel, runs⟩ := (runSource_stuck_iff _).mpr stuck
      change evalSource fuel env expr = .stuck at runs
      rw [exhausted fuel] at runs
      cases runs
  · rintro ⟨noResult, notStuck⟩ fuel
    cases runs : evalSource fuel env expr with
    | exhausted => rfl
    | stuck => exact False.elim (notStuck ((runSource_stuck_iff _).mp ⟨fuel, runs⟩))
    | returned value => exact False.elim (noResult ⟨value, (evalSource_return_iff env expr value).mp ⟨fuel, runs⟩⟩)

end Continuance
