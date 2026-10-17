import Continuance.FunctionSimulation

namespace Continuance

inductive FContinue : FValue → List FFrame → FValue → Prop where
  | done (value : FValue) : FContinue value [] value
  | addLeft (rightEval : FEval saved right (.nat rightValue))
      (rest : FContinue (.nat (leftValue + rightValue)) kont result) :
      FContinue (.nat leftValue) (.addLeft right saved :: kont) result
  | addRight (rest : FContinue (.nat (leftValue + rightValue)) kont result) :
      FContinue (.nat rightValue) (.addRight leftValue :: kont) result
  | bindBody (bodyEval : FEval (.cons boundValue saved) body value)
      (rest : FContinue value kont result) :
      FContinue boundValue (.bindBody body saved :: kont) result
  | restore (rest : FContinue value kont result) :
      FContinue value (.restore saved :: kont) result
  | branchZero (branchEval : FEval saved yes value)
      (rest : FContinue value kont result) :
      FContinue (.nat 0) (.branch yes no saved :: kont) result
  | branchNonzero (nonzero : testValue ≠ 0) (branchEval : FEval saved no value)
      (rest : FContinue value kont result) :
      FContinue (.nat testValue) (.branch yes no saved :: kont) result
  | appFunction (argumentEval : FEval saved argument argumentValue)
      (rest : FContinue argumentValue (.appArgument functionValue saved :: kont) result) :
      FContinue functionValue (.appFunction argument saved :: kont) result
  | appClosure (bodyEval : FEval (.cons argumentValue captured) body value)
      (rest : FContinue value kont result) :
      FContinue argumentValue (.appArgument (.closure body captured) saved :: kont) result
  | appRecClosure
      (bodyEval : FEval (.cons argumentValue (.cons (.recClosure body captured) captured)) body value)
      (rest : FContinue value kont result) :
      FContinue argumentValue (.appArgument (.recClosure body captured) saved :: kont) result

def FConfigEval (config : FConfig) (result : FValue) : Prop :=
  match config.control with
  | .eval expr => ∃ value, FEval config.env expr value ∧ FContinue value config.kont result
  | .ret value => FContinue value config.kont result

theorem fstep_completion {first next : FConfig} (step : FStep first next)
    (finished : FConfigEval next result) : FConfigEval first result := by
  cases step with
  | int env kont value => exact ⟨.nat value, .int _ _, finished⟩
  | var env kont index value found => exact ⟨value, .var _ _ _ found, finished⟩
  | lam env kont body => exact ⟨.closure body env, .lam _ _, finished⟩
  | add env kont left right =>
      obtain ⟨value, evaluation, rest⟩ := finished
      cases rest with
      | addLeft rightEval rest => exact ⟨_, .add _ _ _ _ _ evaluation rightEval, rest⟩
  | addLeft env saved kont right value =>
      obtain ⟨value, evaluation, rest⟩ := finished
      cases rest with
      | addRight rest => exact .addLeft evaluation rest
  | addRight env kont left right => exact .addRight finished
  | letE env kont bound body =>
      obtain ⟨value, evaluation, rest⟩ := finished
      cases rest with
      | bindBody bodyEval rest => exact ⟨_, .letE _ _ _ _ _ evaluation bodyEval, rest⟩
  | bindBody env saved kont body value =>
      obtain ⟨value, evaluation, rest⟩ := finished
      cases rest with
      | restore rest => exact .bindBody evaluation rest
  | restore env saved kont value => exact .restore finished
  | branchZero env kont test yes no =>
      obtain ⟨value, evaluation, rest⟩ := finished
      cases rest with
      | branchZero branchEval rest => exact ⟨_, .ifZero _ _ _ _ _ evaluation branchEval, rest⟩
      | branchNonzero nonzero branchEval rest =>
          exact ⟨_, .ifNonzero _ _ _ _ _ _ evaluation nonzero branchEval, rest⟩
  | branchFalse env saved kont yes no =>
      obtain ⟨value, evaluation, rest⟩ := finished
      exact .branchZero evaluation rest
  | branchTrue env saved kont yes no value nonzero =>
      obtain ⟨value, evaluation, rest⟩ := finished
      exact .branchNonzero nonzero evaluation rest
  | app env kont fn arg =>
      obtain ⟨value, evaluation, rest⟩ := finished
      cases rest with
      | appFunction argumentEval rest =>
          cases rest with
          | appClosure bodyEval rest =>
              exact ⟨_, .appClosure _ _ _ _ _ _ _ evaluation argumentEval bodyEval, rest⟩
          | appRecClosure bodyEval rest =>
              exact ⟨_, .appRecClosure _ _ _ _ _ _ _ evaluation argumentEval bodyEval, rest⟩
  | appFunction env saved kont arg fn =>
      obtain ⟨value, evaluation, rest⟩ := finished
      exact .appFunction evaluation rest
  | appClosure env saved kont body captured argument =>
      obtain ⟨value, evaluation, rest⟩ := finished
      cases rest with
      | restore rest => exact .appClosure evaluation rest
  | appRecClosure env saved kont body captured argument =>
      obtain ⟨value, evaluation, rest⟩ := finished
      cases rest with
      | restore rest => exact .appRecClosure evaluation rest
  | letRec env kont fn body =>
      obtain ⟨value, evaluation, rest⟩ := finished
      cases rest with
      | restore rest => exact ⟨_, .letRec _ _ _ _ evaluation, rest⟩

theorem fsteps_completion {first last : FConfig} (steps : FSteps first last)
    (finished : FConfigEval last result) : FConfigEval first result := by
  induction steps with
  | refl => exact finished
  | tail step rest ih => exact fstep_completion step (ih finished)

theorem fmachine_termination_iff (env : FEnv) (expr : FExpr) (value : FValue) :
    FTerminates ⟨.eval expr, env, []⟩ value ↔ FEval env expr value := by
  constructor
  · rintro ⟨finalEnv, steps⟩
    obtain ⟨value, evaluation, rest⟩ := fsteps_completion steps (.done value)
    cases rest
    exact evaluation
  · intro evaluation
    exact ⟨env, feval_steps evaluation []⟩

def FNormal (config : FConfig) : Prop := ¬ ∃ next, FStep config next

def FStuck (config : FConfig) : Prop :=
  ∃ last, FSteps config last ∧ FNormal last ∧
    ¬ ∃ value env, last = ⟨.ret value, env, []⟩

theorem ftrace_failure_reaches_normal (count : Nat) (config : FConfig)
    (failure : ¬ FTrace count config) : ∃ last, FSteps config last ∧ FNormal last := by
  classical
  induction count generalizing config with
  | zero => exact False.elim (failure trivial)
  | succ count ih =>
      by_cases moves : ∃ next, FStep config next
      · obtain ⟨next, step⟩ := moves
        have noTrace : ¬ FTrace count next := fun trace => failure ⟨next, step, trace⟩
        obtain ⟨last, steps, normal⟩ := ih next noTrace
        exact ⟨last, .tail step steps, normal⟩
      · exact ⟨config, .refl _, moves⟩

theorem fdiverges_iff_no_normal (config : FConfig) :
    FDiverges config ↔ ¬ ∃ last, FSteps config last ∧ FNormal last := by
  classical
  constructor
  · rintro diverges ⟨last, steps, normal⟩
    obtain ⟨next, step, rest⟩ := fsteps_preserve_divergence steps diverges 1
    exact normal ⟨next, step⟩
  · intro noNormal count
    apply Classical.byContradiction
    intro noTrace
    exact noNormal (ftrace_failure_reaches_normal count config noTrace)

theorem fdiverges_iff_no_result_and_not_stuck (env : FEnv) (expr : FExpr) :
    FDiverges ⟨.eval expr, env, []⟩ ↔
      (¬ ∃ value, FEval env expr value) ∧ ¬ FStuck ⟨.eval expr, env, []⟩ := by
  classical
  constructor
  · intro diverges
    refine ⟨?_, ?_⟩
    · rintro ⟨value, evaluation⟩
      exact feval_not_diverging evaluation diverges
    · rintro ⟨last, steps, normal, notReturn⟩
      exact (fdiverges_iff_no_normal _).mp diverges ⟨last, steps, normal⟩
  · rintro ⟨noResult, notStuck⟩
    apply (fdiverges_iff_no_normal _).mpr
    rintro ⟨last, steps, normal⟩
    by_cases returned : ∃ value finalEnv, last = ⟨.ret value, finalEnv, []⟩
    · obtain ⟨value, finalEnv, rfl⟩ := returned
      exact noResult ⟨value, (fmachine_termination_iff env expr value).mp ⟨finalEnv, steps⟩⟩
    · exact notStuck ⟨last, steps, normal, returned⟩


theorem fnormal_return (env : FEnv) (value : FValue) : FNormal ⟨.ret value, env, []⟩ := by
  rintro ⟨next, step⟩
  cases step

theorem fsteps_normal_unique {config first second : FConfig}
    (left : FSteps config first) (leftNormal : FNormal first)
    (right : FSteps config second) (rightNormal : FNormal second) : first = second := by
  induction left generalizing second with
  | refl =>
      cases right with
      | refl => rfl
      | tail step rest => exact False.elim (leftNormal ⟨_, step⟩)
  | tail step rest ih =>
      cases right with
      | refl => exact False.elim (rightNormal ⟨_, step⟩)
      | tail other remaining =>
          have equal := fstep_deterministic step other
          cases equal
          exact ih leftNormal remaining rightNormal

theorem fstuck_iff_no_result_and_not_diverging (env : FEnv) (expr : FExpr) :
    FStuck ⟨.eval expr, env, []⟩ ↔
      (¬ ∃ value, FEval env expr value) ∧ ¬ FDiverges ⟨.eval expr, env, []⟩ := by
  classical
  constructor
  · rintro ⟨last, steps, normal, notReturned⟩
    constructor
    · rintro ⟨value, evaluation⟩
      have equal := fsteps_normal_unique steps normal (feval_steps evaluation [])
        (fnormal_return env value)
      exact notReturned ⟨value, env, equal⟩
    · intro diverges
      exact (fdiverges_iff_no_normal _).mp diverges ⟨last, steps, normal⟩
  · rintro ⟨noResult, notDiverging⟩
    apply Classical.byContradiction
    intro notStuck
    exact notDiverging ((fdiverges_iff_no_result_and_not_stuck env expr).mpr ⟨noResult, notStuck⟩)

end Continuance
