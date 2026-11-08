import Continuance.Typing
import Continuance.Evaluator

namespace Continuance

inductive FFrameTyped : FFrame → FType → FType → Prop where
  | addLeft (environment : FEnvTyped saved context) (rightTyped : FHasType context right .nat) :
      FFrameTyped (.addLeft right saved) .nat .nat
  | addRight : FFrameTyped (.addRight value) .nat .nat
  | bindBody (environment : FEnvTyped saved context) (bodyTyped : FHasType (input :: context) body output) :
      FFrameTyped (.bindBody body saved) input output
  | restore : FFrameTyped (.restore saved) type type
  | branch (environment : FEnvTyped saved context)
      (yesTyped : FHasType context yes type) (noTyped : FHasType context no type) :
      FFrameTyped (.branch yes no saved) .nat type
  | appFunction (environment : FEnvTyped saved context) (argTyped : FHasType context arg input) :
      FFrameTyped (.appFunction arg saved) (.arrow input output) output
  | appArgument (functionTyped : FValueTyped fn (.arrow input output)) :
      FFrameTyped (.appArgument fn saved) input output

inductive FStackTyped : List FFrame → FType → FType → Prop where
  | nil : FStackTyped [] type type
  | cons (frameTyped : FFrameTyped frame input middle) (restTyped : FStackTyped rest middle output) :
      FStackTyped (frame :: rest) input output

inductive FConfigTyped : FConfig → FType → Prop where
  | eval (environment : FEnvTyped env context) (expression : FHasType context expr input)
      (continuation : FStackTyped kont input output) : FConfigTyped ⟨.eval expr, env, kont⟩ output
  | ret (valueTyped : FValueTyped value input) (continuation : FStackTyped kont input output) :
      FConfigTyped ⟨.ret value, env, kont⟩ output

theorem fAdvance_typed_not_stuck (typed : FConfigTyped config type) : fAdvance config ≠ .stuck := by
  cases typed with
  | eval environment expression continuation =>
      cases expression with
      | var found =>
          obtain ⟨value, lookup, valueTyped⟩ := fenv_typed_lookup environment found
          simp [fAdvance, lookup]
      | _ => simp [fAdvance]
  | ret valueTyped continuation =>
      cases continuation with
      | nil => simp [fAdvance]
      | cons frameTyped restTyped =>
          cases frameTyped with
          | addLeft environment rightTyped => cases valueTyped; simp [fAdvance]
          | addRight => cases valueTyped; simp [fAdvance]
          | bindBody environment bodyTyped => simp [fAdvance]
          | restore => simp [fAdvance]
          | branch environment yesTyped noTyped =>
              cases valueTyped
              simp only [fAdvance]
              split <;> simp
          | appFunction environment argTyped => simp [fAdvance]
          | appArgument functionTyped => cases functionTyped <;> simp [fAdvance]

theorem fconfig_progress (typed : FConfigTyped config type) :
    (∃ value env, config = ⟨.ret value, env, []⟩) ∨ ∃ next, FStep config next := by
  cases action : fAdvance config with
  | stuck => exact False.elim (fAdvance_typed_not_stuck typed action)
  | returned value =>
      obtain ⟨env, equal⟩ := fAdvance_returned action
      exact Or.inl ⟨value, env, equal⟩
  | next next => exact Or.inr ⟨next, fAdvance_step action⟩

theorem fconfig_preservation (step : FStep first next) (typed : FConfigTyped first type) :
    FConfigTyped next type := by
  cases step with
  | int env kont value =>
      cases typed with
      | eval environment expression continuation => cases expression; exact .ret .nat continuation
  | var env kont index value found =>
      cases typed with
      | eval environment expression continuation =>
          cases expression with
          | var indexed =>
              obtain ⟨other, lookup, valueTyped⟩ := fenv_typed_lookup environment indexed
              have equal : other = value := Option.some.inj (lookup.symm.trans found)
              subst other
              exact .ret valueTyped continuation
  | add env kont left right =>
      cases typed with
      | eval environment expression continuation =>
          cases expression with
          | add leftTyped rightTyped =>
              exact .eval environment leftTyped (.cons (.addLeft environment rightTyped) continuation)
  | addLeft env saved kont right value =>
      cases typed with
      | ret valueTyped continuation =>
          cases continuation with
          | cons frameTyped restTyped =>
              cases frameTyped with
              | addLeft environment rightTyped => exact .eval environment rightTyped (.cons .addRight restTyped)
  | addRight env kont left right =>
      cases typed with
      | ret valueTyped continuation =>
          cases continuation with
          | cons frameTyped restTyped => cases frameTyped; exact .ret .nat restTyped
  | letE env kont bound body =>
      cases typed with
      | eval environment expression continuation =>
          cases expression with
          | letE boundTyped bodyTyped =>
              exact .eval environment boundTyped (.cons (.bindBody environment bodyTyped) continuation)
  | bindBody env saved kont body value =>
      cases typed with
      | ret valueTyped continuation =>
          cases continuation with
          | cons frameTyped restTyped =>
              cases frameTyped with
              | bindBody environment bodyTyped =>
                  exact .eval (.cons valueTyped environment) bodyTyped (.cons .restore restTyped)
  | restore env saved kont value =>
      cases typed with
      | ret valueTyped continuation =>
          cases continuation with
          | cons frameTyped restTyped => cases frameTyped; exact .ret valueTyped restTyped
  | branchZero env kont test yes no =>
      cases typed with
      | eval environment expression continuation =>
          cases expression with
          | ifZero testTyped yesTyped noTyped =>
              exact .eval environment testTyped (.cons (.branch environment yesTyped noTyped) continuation)
  | branchFalse env saved kont yes no =>
      cases typed with
      | ret valueTyped continuation =>
          cases continuation with
          | cons frameTyped restTyped =>
              cases frameTyped with
              | branch environment yesTyped noTyped => exact .eval environment yesTyped restTyped
  | branchTrue env saved kont yes no value nonzero =>
      cases typed with
      | ret valueTyped continuation =>
          cases continuation with
          | cons frameTyped restTyped =>
              cases frameTyped with
              | branch environment yesTyped noTyped => exact .eval environment noTyped restTyped
  | lam env kont body =>
      cases typed with
      | eval environment expression continuation =>
          cases expression with
          | lam bodyTyped => exact .ret (.closure environment bodyTyped) continuation
  | app env kont fn arg =>
      cases typed with
      | eval environment expression continuation =>
          cases expression with
          | app fnTyped argTyped =>
              exact .eval environment fnTyped (.cons (.appFunction environment argTyped) continuation)
  | appFunction env saved kont arg fn =>
      cases typed with
      | ret valueTyped continuation =>
          cases continuation with
          | cons frameTyped restTyped =>
              cases frameTyped with
              | appFunction environment argTyped =>
                  exact .eval environment argTyped (.cons (.appArgument valueTyped) restTyped)
  | appClosure env saved kont body captured argument =>
      cases typed with
      | ret valueTyped continuation =>
          cases continuation with
          | cons frameTyped restTyped =>
              cases frameTyped with
              | appArgument functionTyped =>
                  cases functionTyped with
                  | closure environment bodyTyped =>
                      exact .eval (.cons valueTyped environment) bodyTyped (.cons .restore restTyped)
  | appRecClosure env saved kont body captured argument =>
      cases typed with
      | ret valueTyped continuation =>
          cases continuation with
          | cons frameTyped restTyped =>
              cases frameTyped with
              | appArgument functionTyped =>
                  cases functionTyped with
                  | recClosure environment bodyTyped =>
                      exact .eval (.cons valueTyped (.cons (.recClosure environment bodyTyped) environment))
                        bodyTyped (.cons .restore restTyped)
  | letRec env kont fn body =>
      cases typed with
      | eval environment expression continuation =>
          cases expression with
          | letRec fnTyped bodyTyped =>
              exact .eval (.cons (.recClosure environment fnTyped) environment) bodyTyped (.cons .restore continuation)

theorem fsteps_preserve_type (steps : FSteps first last) (typed : FConfigTyped first type) :
    FConfigTyped last type := by
  induction steps with
  | refl => exact typed
  | tail step rest ih => exact ih (fconfig_preservation step typed)

theorem fhasType_not_stuck (environment : FEnvTyped env context) (expression : FHasType context expr type) :
    ¬ FStuck ⟨.eval expr, env, []⟩ := by
  rintro ⟨last, steps, normal, notReturned⟩
  have typed := fsteps_preserve_type steps (.eval environment expression .nil)
  rcases fconfig_progress typed with returned | moves
  · exact notReturned returned
  · exact normal moves

theorem feval_preserves_type (evaluation : FEval env expr value)
    (environment : FEnvTyped env context) (expression : FHasType context expr type) :
    FValueTyped value type := by
  have typed := fsteps_preserve_type (feval_steps evaluation []) (.eval environment expression .nil)
  cases typed with
  | ret valueTyped continuation => cases continuation; exact valueTyped

end Continuance
