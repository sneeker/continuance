import Continuance.CPSSemantics
import Continuance.SourceSemantics

namespace Continuance

def cps (expr : Expr) (env : Env := []) : Config :=
  ⟨.eval (translate expr), env, []⟩

theorem translate_steps (evaluation : Eval env expr value) :
    ∀ kont,
      Steps ⟨.eval (translate expr), env, kont⟩
        ⟨.ret value, env, kont⟩ := by
  induction evaluation with
  | int env value =>
      intro kont
      exact .tail (.int env kont value) (.refl _)
  | var env index value found =>
      intro kont
      exact .tail (.var env kont index value found) (.refl _)
  | add env left right leftValue rightValue leftEval rightEval
      ihLeft ihRight =>
      intro kont
      have beginAdd :
          Step ⟨.eval (translate (.add left right)), env, kont⟩
            ⟨.eval (translate left), env,
              .addLeft (translate right) env :: kont⟩ := by
        simpa [translate] using
          (Step.add env kont (translate left) (translate right))
      have leftRun := ihLeft (.addLeft (translate right) env :: kont)
      have continueRight :
          Step ⟨.ret leftValue, env,
              .addLeft (translate right) env :: kont⟩
            ⟨.eval (translate right), env,
              .addRight leftValue :: kont⟩ :=
        .addLeft env env kont (translate right) leftValue
      have rightRun := ihRight (.addRight leftValue :: kont)
      have finishAdd :
          Step ⟨.ret rightValue, env, .addRight leftValue :: kont⟩
            ⟨.ret (leftValue + rightValue), env, kont⟩ :=
        .addRight env kont leftValue rightValue
      exact Steps.trans (.tail beginAdd leftRun)
        (Steps.trans (.tail continueRight rightRun)
          (.tail finishAdd (.refl _)))
  | letE env bound body boundValue result boundEval bodyEval
      ihBound ihBody =>
      intro kont
      have beginLet :
          Step ⟨.eval (translate (.letE bound body)), env, kont⟩
            ⟨.eval (translate bound), env,
              .bindBody (translate body) env :: kont⟩ := by
        simpa [translate] using
          (Step.bind env kont (translate bound) (translate body))
      have boundRun := ihBound
        (.bindBody (translate body) env :: kont)
      have continueBody :
          Step ⟨.ret boundValue, env,
              .bindBody (translate body) env :: kont⟩
            ⟨.eval (translate body), boundValue :: env,
              .restore env :: kont⟩ :=
        .bindBody env env kont (translate body) boundValue
      have bodyRun := ihBody (.restore env :: kont)
      have restoreEnv :
          Step ⟨.ret result, boundValue :: env, .restore env :: kont⟩
            ⟨.ret result, env, kont⟩ :=
        .restore (boundValue :: env) env kont result
      exact Steps.trans (.tail beginLet boundRun)
        (Steps.trans (.tail continueBody bodyRun)
          (.tail restoreEnv (.refl _)))
  | ifZero env test yes no result testEval branchEval ihTest ihBranch =>
      intro kont
      have beginBranch :
          Step ⟨.eval (translate (.ifZero test yes no)), env, kont⟩
            ⟨.eval (translate test), env,
              .branch (translate yes) (translate no) env :: kont⟩ := by
        simpa [translate] using
          (Step.branchZero env kont (translate test)
            (translate yes) (translate no))
      have testRun :=
        ihTest (.branch (translate yes) (translate no) env :: kont)
      have continueYes :
          Step ⟨.ret 0, env,
              .branch (translate yes) (translate no) env :: kont⟩
            ⟨.eval (translate yes), env, kont⟩ :=
        .branchFalse env env kont (translate yes) (translate no)
      exact Steps.trans (.tail beginBranch testRun)
        (Steps.trans (.tail continueYes (ihBranch kont)) (.refl _))
  | ifNonzero env test yes no testValue result testEval nonzero
      branchEval ihTest ihBranch =>
      intro kont
      have beginBranch :
          Step ⟨.eval (translate (.ifZero test yes no)), env, kont⟩
            ⟨.eval (translate test), env,
              .branch (translate yes) (translate no) env :: kont⟩ := by
        simpa [translate] using
          (Step.branchZero env kont (translate test)
            (translate yes) (translate no))
      have testRun :=
        ihTest (.branch (translate yes) (translate no) env :: kont)
      have continueNo :
          Step ⟨.ret testValue, env,
              .branch (translate yes) (translate no) env :: kont⟩
            ⟨.eval (translate no), env, kont⟩ :=
        .branchTrue env env kont (translate yes) (translate no)
          testValue nonzero
      exact Steps.trans (.tail beginBranch testRun)
        (Steps.trans (.tail continueNo (ihBranch kont)) (.refl _))

theorem cps_preserves (evaluation : Eval env expr value) :
    Terminates (cps expr env) value := by
  exact ⟨env, by simpa [cps] using translate_steps evaluation []⟩

end Continuance
