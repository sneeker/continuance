import Continuance.Functions

namespace Continuance

theorem FSteps.trans {first middle last : FConfig}
    (left : FSteps first middle) (right : FSteps middle last) :
    FSteps first last := by
  induction left generalizing last with
  | refl => exact right
  | tail step _ ih => exact .tail step (ih right)

theorem FTSteps.trans {first middle last : FTConfig}
    (left : FTSteps first middle) (right : FTSteps middle last) :
    FTSteps first last := by
  induction left generalizing last with
  | refl => exact right
  | tail step _ ih => exact .tail step (ih right)

def FTTerminates (config : FTConfig) (value : FTValue) : Prop :=
  ∃ env, FTSteps config ⟨.ret value, env, []⟩

theorem feval_steps (evaluation : FEval env expr value) :
    ∀ kont, FSteps ⟨.eval expr, env, kont⟩ ⟨.ret value, env, kont⟩ := by
  induction evaluation with
  | int env value =>
      intro kont
      exact .tail (.int env kont value) (.refl _)
  | var env index value found =>
      intro kont
      exact .tail (.var env kont index value found) (.refl _)
  | add env left right leftValue rightValue leftEval rightEval ihLeft ihRight =>
      intro kont
      have first :
          FStep ⟨.eval (.add left right), env, kont⟩
            ⟨.eval left, env, .addLeft right env :: kont⟩ :=
        .add env kont left right
      have leftRun := ihLeft (.addLeft right env :: kont)
      have second :
          FStep ⟨.ret (.nat leftValue), env, .addLeft right env :: kont⟩
            ⟨.eval right, env, .addRight leftValue :: kont⟩ :=
        .addLeft env env kont right leftValue
      have rightRun := ihRight (.addRight leftValue :: kont)
      have third :
          FStep ⟨.ret (.nat rightValue), env,
            .addRight leftValue :: kont⟩
            ⟨.ret (.nat (leftValue + rightValue)), env, kont⟩ :=
        .addRight env kont leftValue rightValue
      exact FSteps.trans (.tail first leftRun)
        (FSteps.trans (.tail second rightRun) (.tail third (.refl _)))
  | letE env bound body boundValue result boundEval bodyEval ihBound ihBody =>
      intro kont
      have first :
          FStep ⟨.eval (.letE bound body), env, kont⟩
            ⟨.eval bound, env, .bindBody body env :: kont⟩ :=
        .letE env kont bound body
      have boundRun := ihBound (.bindBody body env :: kont)
      have second :
          FStep ⟨.ret boundValue, env, .bindBody body env :: kont⟩
            ⟨.eval body, .cons boundValue env, .restore env :: kont⟩ :=
        .bindBody env env kont body boundValue
      have bodyRun := ihBody (.restore env :: kont)
      have third :
          FStep ⟨.ret result, .cons boundValue env, .restore env :: kont⟩
            ⟨.ret result, env, kont⟩ :=
        .restore (.cons boundValue env) env kont result
      exact FSteps.trans (.tail first boundRun)
        (FSteps.trans (.tail second bodyRun) (.tail third (.refl _)))
  | ifZero env test yes no result testEval branchEval ihTest ihBranch =>
      intro kont
      have first :
          FStep ⟨.eval (.ifZero test yes no), env, kont⟩
            ⟨.eval test, env, .branch yes no env :: kont⟩ :=
        .branchZero env kont test yes no
      have testRun := ihTest (.branch yes no env :: kont)
      have second :
          FStep ⟨.ret (.nat 0), env, .branch yes no env :: kont⟩
            ⟨.eval yes, env, kont⟩ :=
        .branchFalse env env kont yes no
      exact FSteps.trans (.tail first testRun)
        (.tail second (ihBranch kont))
  | ifNonzero env test yes no testValue result testEval nonzero
      branchEval ihTest ihBranch =>
      intro kont
      have first :
          FStep ⟨.eval (.ifZero test yes no), env, kont⟩
            ⟨.eval test, env, .branch yes no env :: kont⟩ :=
        .branchZero env kont test yes no
      have testRun := ihTest (.branch yes no env :: kont)
      have second :
          FStep ⟨.ret (.nat testValue), env,
            .branch yes no env :: kont⟩ ⟨.eval no, env, kont⟩ :=
        .branchTrue env env kont yes no testValue nonzero
      exact FSteps.trans (.tail first testRun)
        (.tail second (ihBranch kont))
  | lam env body =>
      intro kont
      exact .tail (.lam env kont body) (.refl _)
  | appClosure env fn arg body captured argument result fnEval argEval
      bodyEval ihFn ihArg ihBody =>
      intro kont
      have first :
          FStep ⟨.eval (.app fn arg), env, kont⟩
            ⟨.eval fn, env, .appFunction arg env :: kont⟩ :=
        .app env kont fn arg
      have fnRun := ihFn (.appFunction arg env :: kont)
      have second :
          FStep ⟨.ret (.closure body captured), env,
            .appFunction arg env :: kont⟩
            ⟨.eval arg, env,
              .appArgument (.closure body captured) env :: kont⟩ :=
        .appFunction env env kont arg (.closure body captured)
      have argRun := ihArg
        (.appArgument (.closure body captured) env :: kont)
      have third :
          FStep ⟨.ret argument, env,
            .appArgument (.closure body captured) env :: kont⟩
            ⟨.eval body, .cons argument captured, .restore env :: kont⟩ :=
        .appClosure env env kont body captured argument
      have bodyRun := ihBody (.restore env :: kont)
      have fourth :
          FStep ⟨.ret result, .cons argument captured, .restore env :: kont⟩
            ⟨.ret result, env, kont⟩ :=
        .restore (.cons argument captured) env kont result
      exact FSteps.trans (.tail first fnRun)
        (FSteps.trans (.tail second argRun)
          (FSteps.trans (.tail third bodyRun) (.tail fourth (.refl _))))
  | appRecClosure env fn arg body captured argument result fnEval argEval
      bodyEval ihFn ihArg ihBody =>
      intro kont
      have first :
          FStep ⟨.eval (.app fn arg), env, kont⟩
            ⟨.eval fn, env, .appFunction arg env :: kont⟩ :=
        .app env kont fn arg
      have fnRun := ihFn (.appFunction arg env :: kont)
      have second :
          FStep ⟨.ret (.recClosure body captured), env,
            .appFunction arg env :: kont⟩
            ⟨.eval arg, env,
              .appArgument (.recClosure body captured) env :: kont⟩ :=
        .appFunction env env kont arg (.recClosure body captured)
      have argRun := ihArg
        (.appArgument (.recClosure body captured) env :: kont)
      let recursiveEnv : FEnv :=
        .cons argument (.cons (.recClosure body captured) captured)
      have third :
          FStep ⟨.ret argument, env,
            .appArgument (.recClosure body captured) env :: kont⟩
            ⟨.eval body, recursiveEnv, .restore env :: kont⟩ :=
        .appRecClosure env env kont body captured argument
      have bodyRun := ihBody (.restore env :: kont)
      have fourth :
          FStep ⟨.ret result, recursiveEnv, .restore env :: kont⟩
            ⟨.ret result, env, kont⟩ :=
        .restore recursiveEnv env kont result
      exact FSteps.trans (.tail first fnRun)
        (FSteps.trans (.tail second argRun)
          (FSteps.trans (.tail third bodyRun) (.tail fourth (.refl _))))
  | letRec env fn body result bodyEval ihBody =>
      intro kont
      let recursiveEnv : FEnv := .cons (.recClosure fn env) env
      have first :
          FStep ⟨.eval (.letRec fn body), env, kont⟩
            ⟨.eval body, recursiveEnv, .restore env :: kont⟩ :=
        .letRec env kont fn body
      have bodyRun := ihBody (.restore env :: kont)
      have second :
          FStep ⟨.ret result, recursiveEnv, .restore env :: kont⟩
            ⟨.ret result, env, kont⟩ :=
        .restore recursiveEnv env kont result
      exact FSteps.trans (.tail first bodyRun) (.tail second (.refl _))

theorem function_termination_preservation
    (evaluation : FEval env expr value) :
    FTTerminates ⟨.eval (ftranslate expr), mapFEnv env, []⟩
      (mapFValue value) := by
  have sourceRun := feval_steps evaluation []
  have targetRun := fsteps_translates sourceRun
  exact ⟨mapFEnv env, by simpa [mapFConfig] using targetRun⟩

theorem identity_machine_terminates :
    FTTerminates
      (mapFConfig ⟨.eval identityApplication, FEnv.nil, []⟩)
      (.nat 7) :=
  function_termination_preservation identityApplication_eval

theorem recursive_machine_terminates :
    FTTerminates
      (mapFConfig ⟨.eval recursiveApplication, FEnv.nil, []⟩)
      (.nat 9) :=
  function_termination_preservation recursiveApplication_eval

theorem closure_capture_machine_terminates :
    FTTerminates
      (mapFConfig ⟨.eval closureCapture, FEnv.nil, []⟩)
      (.nat 7) :=
  function_termination_preservation closureCapture_eval

mutual
  def unmapFValue : FTValue → FValue
    | .nat value => .nat value
    | .closure body env => .closure (funtranslate body) (unmapFEnv env)
    | .recClosure body env => .recClosure (funtranslate body) (unmapFEnv env)

  def unmapFEnv : FTEnv → FEnv
    | .nil => .nil
    | .cons value rest => .cons (unmapFValue value) (unmapFEnv rest)
end

@[simp] theorem fLookup_unmapFEnv (env : FTEnv) (index : Nat) :
    fLookup (unmapFEnv env) index = Option.map unmapFValue (ftLookup env index) := by
  induction index generalizing env with
  | zero => cases env <;> rfl
  | succ index ih =>
      cases env with
      | nil => rfl
      | cons value rest => exact ih rest

def unmapFFrame : FTFrame → FFrame
  | .addLeft right env => .addLeft (funtranslate right) (unmapFEnv env)
  | .addRight value => .addRight value
  | .bindBody body env => .bindBody (funtranslate body) (unmapFEnv env)
  | .restore env => .restore (unmapFEnv env)
  | .branch yes no env =>
      .branch (funtranslate yes) (funtranslate no) (unmapFEnv env)
  | .appFunction arg env => .appFunction (funtranslate arg) (unmapFEnv env)
  | .appArgument fn env => .appArgument (unmapFValue fn) (unmapFEnv env)

def unmapFConfig (config : FTConfig) : FConfig :=
  { control := match config.control with
      | .eval expr => .eval (funtranslate expr)
      | .ret value => .ret (unmapFValue value)
    env := unmapFEnv config.env
    kont := config.kont.map unmapFFrame }

mutual
  @[simp] theorem unmapFValue_mapFValue (value : FValue) :
      unmapFValue (mapFValue value) = value := by
    cases value <;> simp [mapFValue, unmapFValue, unmapFEnv_mapFEnv]

  @[simp] theorem unmapFEnv_mapFEnv (env : FEnv) :
      unmapFEnv (mapFEnv env) = env := by
    cases env <;> simp [mapFEnv, unmapFEnv, unmapFValue_mapFValue, unmapFEnv_mapFEnv]
end

@[simp] theorem unmapFFrame_mapFFrame (frame : FFrame) :
    unmapFFrame (mapFFrame frame) = frame := by
  cases frame <;> simp [mapFFrame, unmapFFrame]

@[simp] theorem unmapFConfig_mapFConfig (config : FConfig) :
    unmapFConfig (mapFConfig config) = config := by
  cases config with
  | mk control env kont =>
      cases control <;> simp [mapFConfig, unmapFConfig, List.map_map, Function.comp_def]

theorem ftstep_reflects {first next : FTConfig} (step : FTStep first next) :
    FStep (unmapFConfig first) (unmapFConfig next) := by
  cases step <;> simp [unmapFConfig, unmapFFrame, unmapFValue, unmapFEnv, funtranslate]
  all_goals first
    | (apply FStep.var; simpa only [fLookup_unmapFEnv] using
        congrArg (Option.map unmapFValue) (by assumption))
    | (constructor <;> assumption)

theorem ftsteps_reflects {first last : FTConfig} (steps : FTSteps first last) :
    FSteps (unmapFConfig first) (unmapFConfig last) := by
  induction steps with
  | refl => exact .refl _
  | tail step _ ih => exact .tail (ftstep_reflects step) ih

theorem fttrace_reflects {count : Nat} {config : FTConfig}
    (trace : FTTrace count config) : FTrace count (unmapFConfig config) := by
  induction count generalizing config with
  | zero => trivial
  | succ count ih =>
      obtain ⟨next, step, rest⟩ := trace
      exact ⟨unmapFConfig next, ftstep_reflects step, ih rest⟩

theorem function_divergence_iff (config : FConfig) :
    FTDiverges (mapFConfig config) ↔ FDiverges config := by
  constructor
  · intro diverges count
    simpa using fttrace_reflects (diverges count)
  · exact divergence_preservation

mutual
  @[simp] theorem mapFValue_unmapFValue (value : FTValue) :
      mapFValue (unmapFValue value) = value := by
    cases value <;> simp [mapFValue, unmapFValue, mapFEnv_unmapFEnv]

  @[simp] theorem mapFEnv_unmapFEnv (env : FTEnv) :
      mapFEnv (unmapFEnv env) = env := by
    cases env <;> simp [mapFEnv, unmapFEnv, mapFValue_unmapFValue, mapFEnv_unmapFEnv]
end

theorem fteval_reflects {env : FTEnv} {expr : FTExpr} {value : FTValue}
    (evaluation : FTEval env expr value) :
    FEval (unmapFEnv env) (funtranslate expr) (unmapFValue value) := by
  induction evaluation <;> simp only [unmapFEnv, unmapFValue, funtranslate] at *
  all_goals first
    | (apply FEval.var; simpa only [fLookup_unmapFEnv] using
        congrArg (Option.map unmapFValue) (by assumption))
    | (apply FEval.int <;> assumption)
    | (apply FEval.add <;> assumption)
    | (apply FEval.letE <;> assumption)
    | (apply FEval.ifZero <;> assumption)
    | (apply FEval.ifNonzero <;> assumption)
    | (apply FEval.lam <;> assumption)
    | (apply FEval.appClosure <;> assumption)
    | (apply FEval.appRecClosure <;> assumption)
    | (apply FEval.letRec <;> assumption)

theorem function_evaluation_iff (env : FEnv) (expr : FExpr) (value : FValue) :
    FTEval (mapFEnv env) (ftranslate expr) (mapFValue value) ↔
      FEval env expr value := by
  constructor
  · intro evaluation
    simpa using fteval_reflects evaluation
  · exact fsemantic_preservation

def FTerminates (config : FConfig) (value : FValue) : Prop :=
  ∃ env, FSteps config ⟨.ret value, env, []⟩

theorem function_machine_termination_iff (config : FConfig) (value : FValue) :
    FTTerminates (mapFConfig config) (mapFValue value) ↔
      FTerminates config value := by
  constructor
  · rintro ⟨env, steps⟩
    exact ⟨unmapFEnv env, by
      have reflected := ftsteps_reflects steps
      rw [unmapFConfig_mapFConfig] at reflected
      simpa [unmapFConfig] using reflected⟩
  · rintro ⟨env, steps⟩
    exact ⟨mapFEnv env, by
      simpa [mapFConfig] using fsteps_translates steps⟩


theorem fstep_deterministic {config first second : FConfig}
    (left : FStep config first) (right : FStep config second) : first = second := by
  cases left <;> cases right <;> simp_all

theorem fstep_preserves_divergence {first next : FConfig}
    (step : FStep first next) (diverges : FDiverges first) : FDiverges next := by
  intro count
  obtain ⟨other, otherStep, trace⟩ := diverges (count + 1)
  have equal := fstep_deterministic step otherStep
  exact equal.symm ▸ trace

theorem fsteps_preserve_divergence {first last : FConfig}
    (steps : FSteps first last) (diverges : FDiverges first) : FDiverges last := by
  induction steps with
  | refl => exact diverges
  | tail step rest ih => exact ih (fstep_preserves_divergence step diverges)

theorem feval_not_diverging (evaluation : FEval env expr value) :
    ¬ FDiverges ⟨.eval expr, env, []⟩ := by
  intro diverges
  have finished := fsteps_preserve_divergence (feval_steps evaluation []) diverges
  obtain ⟨next, step, trace⟩ := finished 1
  cases step

end Continuance
