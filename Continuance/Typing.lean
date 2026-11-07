import Continuance.Scope

namespace Continuance

inductive FType where
  | nat
  | arrow : FType → FType → FType
  deriving DecidableEq, Repr

inductive FHasType : List FType → FExpr → FType → Prop where
  | int : FHasType context (.int value) .nat
  | var (found : context[index]? = some type) : FHasType context (.var index) type
  | add (leftTyped : FHasType context left .nat) (rightTyped : FHasType context right .nat) :
      FHasType context (.add left right) .nat
  | letE (boundTyped : FHasType context bound input) (bodyTyped : FHasType (input :: context) body output) :
      FHasType context (.letE bound body) output
  | ifZero (testTyped : FHasType context test .nat)
      (yesTyped : FHasType context yes type) (noTyped : FHasType context no type) :
      FHasType context (.ifZero test yes no) type
  | lam (bodyTyped : FHasType (input :: context) body output) :
      FHasType context (.lam body) (.arrow input output)
  | app (fnTyped : FHasType context fn (.arrow input output)) (argTyped : FHasType context arg input) :
      FHasType context (.app fn arg) output
  | letRec (fnTyped : FHasType (input :: .arrow input output :: context) fn output)
      (bodyTyped : FHasType (.arrow input output :: context) body type) :
      FHasType context (.letRec fn body) type

mutual
  inductive FValueTyped : FValue → FType → Prop where
    | nat : FValueTyped (.nat value) .nat
    | closure (captured : FEnvTyped env context)
        (bodyTyped : FHasType (input :: context) body output) :
        FValueTyped (.closure body env) (.arrow input output)
    | recClosure (captured : FEnvTyped env context)
        (bodyTyped : FHasType (input :: .arrow input output :: context) body output) :
        FValueTyped (.recClosure body env) (.arrow input output)

  inductive FEnvTyped : FEnv → List FType → Prop where
    | nil : FEnvTyped .nil []
    | cons (valueTyped : FValueTyped value type) (restTyped : FEnvTyped env context) :
        FEnvTyped (.cons value env) (type :: context)
end

theorem fhasType_scoped (typed : FHasType context expr type) : expr.scoped context.length = true := by
  induction typed with
  | var found =>
      obtain ⟨bound, equal⟩ := List.getElem?_eq_some_iff.mp found
      simpa [FExpr.scoped] using bound
  | _ => simp_all [FExpr.scoped, Nat.add_assoc]

theorem fenv_typed_lookup (typed : FEnvTyped env context)
    (found : context[index]? = some type) :
    ∃ value, fLookup env index = some value ∧ FValueTyped value type := by
  induction index generalizing env context with
  | zero =>
      cases typed with
      | nil => simp at found
      | cons value rest =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          cases found
          exact ⟨_, rfl, value⟩
  | succ index ih =>
      cases typed with
      | nil => simp at found
      | cons value rest => exact ih rest found

end Continuance
