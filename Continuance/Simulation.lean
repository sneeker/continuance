import Continuance.SourceSemantics
import Continuance.CPSSemantics
import Continuance.Transform

namespace Continuance

def targetFrame : SourceFrame → Frame
  | .addLeft right env => .addLeft (translate right) env
  | .addRight value => .addRight value
  | .bindBody body env => .bindBody (translate body) env
  | .restore env => .restore env
  | .branch yes no env => .branch (translate yes) (translate no) env

def targetConfig (config : SourceConfig) : Config :=
  { control := match config.control with
      | .eval expr => .eval (translate expr)
      | .ret value => .ret value
    env := config.env
    kont := config.kont.map targetFrame }

def sourceFrame : Frame → SourceFrame
  | .addLeft right env => .addLeft (untranslate right) env
  | .addRight value => .addRight value
  | .bindBody body env => .bindBody (untranslate body) env
  | .restore env => .restore env
  | .branch yes no env =>
      .branch (untranslate yes) (untranslate no) env

@[simp] theorem sourceFrame_targetFrame (frame : SourceFrame) :
    sourceFrame (targetFrame frame) = frame := by
  cases frame <;> simp [sourceFrame, targetFrame]

@[simp] theorem targetFrame_sourceFrame (frame : Frame) :
    targetFrame (sourceFrame frame) = frame := by
  cases frame <;> simp [sourceFrame, targetFrame]

@[simp] theorem sourceFrames_targetFrames (frames : List SourceFrame) :
    (frames.map targetFrame).map sourceFrame = frames := by
  induction frames with
  | nil => rfl
  | cons frame rest ih => simp [ih]

@[simp] theorem targetFrames_sourceFrames (frames : List Frame) :
    (frames.map sourceFrame).map targetFrame = frames := by
  induction frames with
  | nil => rfl
  | cons frame rest ih => simp [ih]

def sourceConfig (config : Config) : SourceConfig :=
  { control := match config.control with
      | .eval expr => .eval (untranslate expr)
      | .ret value => .ret value
    env := config.env
    kont := config.kont.map sourceFrame }

@[simp] theorem sourceConfig_targetConfig (config : SourceConfig) :
    sourceConfig (targetConfig config) = config := by
  cases config with
  | mk control env kont =>
      cases control <;>
        simp [sourceConfig, targetConfig, Function.comp_def]

@[simp] theorem targetConfig_sourceConfig (config : Config) :
    targetConfig (sourceConfig config) = config := by
  cases config with
  | mk control env kont =>
      cases control <;>
        simp [sourceConfig, targetConfig, Function.comp_def]

def SimulationRelation (source : SourceConfig) (target : Config) : Prop :=
  target = targetConfig source

theorem sourceStep_translates {first next : SourceConfig}
    (step : SourceStep first next) :
    Step (targetConfig first) (targetConfig next) := by
  cases step <;> simp [targetConfig, targetFrame, translate] <;>
    constructor <;> assumption

theorem sourceSteps_translates {first last : SourceConfig}
    (steps : SourceSteps first last) :
    Steps (targetConfig first) (targetConfig last) := by
  induction steps with
  | refl => exact .refl _
  | tail step _ ih => exact .tail (sourceStep_translates step) ih

theorem targetStep_reflects {first last : Config}
    (step : Step first last) :
    SourceStep (sourceConfig first) (sourceConfig last) := by
  cases step <;> simp [sourceConfig, sourceFrame, untranslate] <;>
    constructor <;> assumption

theorem simulation_forward {source next : SourceConfig} {target : Config}
    (related : SimulationRelation source target)
    (step : SourceStep source next) :
    ∃ targetNext, Step target targetNext ∧
      SimulationRelation next targetNext := by
  subst target
  exact ⟨targetConfig next, sourceStep_translates step, rfl⟩

theorem targetSteps_reflects {first last : Config}
    (steps : Steps first last) :
    SourceSteps (sourceConfig first) (sourceConfig last) := by
  induction steps with
  | refl => exact .refl _
  | tail step _ ih => exact .tail (targetStep_reflects step) ih

theorem simulation_backward {source : SourceConfig} {target targetNext : Config}
    (related : SimulationRelation source target)
    (step : Step target targetNext) :
    ∃ sourceNext, SourceStep source sourceNext ∧
      SimulationRelation sourceNext targetNext := by
  subst target
  exact ⟨sourceConfig targetNext, by
    simpa using targetStep_reflects step,
    (targetConfig_sourceConfig targetNext).symm⟩

theorem sourceEval_steps (evaluation : Eval env expr value) :
    ∀ kont, SourceSteps
      ⟨.eval expr, env, kont⟩
      ⟨.ret value, env, kont⟩ := by
  induction evaluation with
  | int env value =>
      intro kont
      exact .tail (.int env kont value) (.refl _)
  | var env index value found =>
      intro kont
      exact .tail (.var env kont index value found) (.refl _)
  | add env left right leftValue rightValue leftEval rightEval ihLeft ihRight =>
      intro kont
      have beginAdd :
          SourceStep ⟨.eval (.add left right), env, kont⟩
            ⟨.eval left, env, .addLeft right env :: kont⟩ :=
        .add env kont left right
      have leftRun := ihLeft (.addLeft right env :: kont)
      have continueRight :
          SourceStep ⟨.ret leftValue, env,
              .addLeft right env :: kont⟩
            ⟨.eval right, env, .addRight leftValue :: kont⟩ :=
        .addLeft env env kont right leftValue
      have rightRun := ihRight (.addRight leftValue :: kont)
      have finishAdd :
          SourceStep ⟨.ret rightValue, env, .addRight leftValue :: kont⟩
            ⟨.ret (leftValue + rightValue), env, kont⟩ :=
        .addRight env kont leftValue rightValue
      exact SourceSteps.trans (.tail beginAdd leftRun)
        (SourceSteps.trans (.tail continueRight rightRun)
          (.tail finishAdd (.refl _)))
  | letE env bound body boundValue result boundEval bodyEval ihBound ihBody =>
      intro kont
      have beginLet :
          SourceStep ⟨.eval (.letE bound body), env, kont⟩
            ⟨.eval bound, env, .bindBody body env :: kont⟩ :=
        .bind env kont bound body
      have boundRun := ihBound (.bindBody body env :: kont)
      have continueBody :
          SourceStep ⟨.ret boundValue, env, .bindBody body env :: kont⟩
            ⟨.eval body, boundValue :: env,
              .restore env :: kont⟩ :=
        .bindBody env env kont body boundValue
      have bodyRun := ihBody (.restore env :: kont)
      have restoreEnv :
          SourceStep ⟨.ret result, boundValue :: env, .restore env :: kont⟩
            ⟨.ret result, env, kont⟩ :=
        .restore (boundValue :: env) env kont result
      exact SourceSteps.trans (.tail beginLet boundRun)
        (SourceSteps.trans (.tail continueBody bodyRun)
          (.tail restoreEnv (.refl _)))
  | ifZero env test yes no result testEval branchEval ihTest ihBranch =>
      intro kont
      have beginBranch :
          SourceStep ⟨.eval (.ifZero test yes no), env, kont⟩
            ⟨.eval test, env, .branch yes no env :: kont⟩ :=
        .branchZero env kont test yes no
      have testRun :=
        ihTest (.branch yes no env :: kont)
      have continueYes :
          SourceStep ⟨.ret 0, env, .branch yes no env :: kont⟩
            ⟨.eval yes, env, kont⟩ :=
        .branchFalse env env kont yes no
      exact SourceSteps.trans (.tail beginBranch testRun)
        (SourceSteps.trans (.tail continueYes (ihBranch kont)) (.refl _))
  | ifNonzero env test yes no testValue result testEval nonzero
      branchEval ihTest ihBranch =>
      intro kont
      have beginBranch :
          SourceStep ⟨.eval (.ifZero test yes no), env, kont⟩
            ⟨.eval test, env, .branch yes no env :: kont⟩ :=
        .branchZero env kont test yes no
      have testRun := ihTest (.branch yes no env :: kont)
      have continueNo :
          SourceStep ⟨.ret testValue, env, .branch yes no env :: kont⟩
            ⟨.eval no, env, kont⟩ :=
        .branchTrue env env kont yes no testValue nonzero
      exact SourceSteps.trans (.tail beginBranch testRun)
        (SourceSteps.trans (.tail continueNo (ihBranch kont)) (.refl _))

theorem simulation (evaluation : Eval env expr value) :
    Steps
      (targetConfig ⟨.eval expr, env, []⟩)
      (targetConfig ⟨.ret value, env, []⟩) :=
  sourceSteps_translates (sourceEval_steps evaluation [])

theorem termination (evaluation : Eval env expr value) :
    Terminates (cps expr env) value := by
  exact ⟨env, by simpa [cps, targetConfig] using simulation evaluation⟩

theorem termination_reflects
    (targetTerminates : Terminates (cps expr env) value) :
    SourceTerminates ⟨.eval expr, env, []⟩ value := by
  rcases targetTerminates with ⟨finalEnv, targetSteps⟩
  have sourceSteps := targetSteps_reflects targetSteps
  exact ⟨finalEnv, by
    simpa [sourceConfig, cps, targetConfig] using sourceSteps⟩

end Continuance
