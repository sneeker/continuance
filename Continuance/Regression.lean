import Continuance.Divergence
import Continuance.Safety

namespace Continuance

def loopingBody : FExpr := .app (.var 1) (.var 0)

def loopingTerm : FExpr := .letRec loopingBody (.app (.var 0) (.int 0))

def strictnessRegression : FExpr := .add (.lam (.var 0)) loopingTerm

theorem strictnessRegression_source_not_diverging :
    ¬ FDiverges ⟨.eval strictnessRegression, .nil, []⟩ := by
  intro diverges
  obtain ⟨first, step, rest⟩ := diverges 3
  cases step
  obtain ⟨second, step, rest⟩ := rest
  cases step
  obtain ⟨third, step, rest⟩ := rest
  cases step

def loopingCode : CPSExpr :=
  .letCont 6 7 (.jump (.var 5) (.var 7))
    (.apply (.var 3) (.var 4) (.var 6))

def loopingClosure (captured : CPSEnv) : CPSValue :=
  .recClosure 3 4 5 loopingCode captured

def loopingEnvironment (captured : CPSEnv) (kont : CPSValue) : CPSEnv :=
  .bind 4 (.nat 0) (.bind 3 (loopingClosure captured) (.bind 5 kont captured))

theorem loopingCode_diverges (captured : CPSEnv) (kont : CPSValue) :
    CPSDiverges (loopingEnvironment captured kont) loopingCode := by
  intro fuel
  induction fuel using Nat.strongRecOn generalizing kont with
  | ind fuel ih =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
          cases fuel with
          | zero => rfl
          | succ fuel =>
              simpa [loopingCode, loopingEnvironment, loopingClosure, evalCPSResult,
                cpsAtomValue, cpsLookup] using
                ih fuel (by omega)
                  (.continuation 7 (.jump (.var 5) (.var 7)) (loopingEnvironment captured kont))

theorem strictnessRegression_target_stuck :
    CPSStuck .nil (cpsTransform strictnessRegression) := by
  exact ⟨2, rfl⟩

theorem strictnessRegression_target_not_diverging :
    ¬ CPSDiverges .nil (cpsTransform strictnessRegression) := by
  intro diverges
  exact cpsDiverges_not_stuck diverges strictnessRegression_target_stuck

def recursiveDivergence : FExpr := .app (.lam loopingTerm) (.int 0)

theorem recursiveDivergence_typed : FHasType [] recursiveDivergence .nat := by
  exact .app (.lam (.letRec (.app (.var rfl) (.var rfl)) (.app (.var rfl) .int))) .int

theorem recursiveDivergence_target : CPSDiverges .nil (cpsTransform recursiveDivergence) := by
  intro fuel
  cases fuel with
  | zero => rfl
  | succ fuel =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
          cases fuel with
          | zero => rfl
          | succ fuel =>
              cases fuel with
              | zero => rfl
              | succ fuel =>
                  cases fuel with
                  | zero => rfl
                  | succ fuel =>
                      cases fuel with
                      | zero => rfl
                      | succ fuel =>
                          exact loopingCode_diverges _ _ fuel

theorem recursiveDivergence_source : FDiverges ⟨.eval recursiveDivergence, .nil, []⟩ :=
  (cpsTransform_divergence_iff recursiveDivergence).mpr recursiveDivergence_target

theorem recursiveDivergence_exhausted (fuel : Nat) :
    evalSource fuel .nil recursiveDivergence = .exhausted :=
  (evalSource_divergence_iff .nil recursiveDivergence).mpr recursiveDivergence_source fuel

def invalidFunctionDivergence : FExpr := .app (.int 0) recursiveDivergence

theorem invalidFunctionDivergence_target : CPSDiverges .nil (cpsTransform invalidFunctionDivergence) := by
  intro fuel
  cases fuel with
  | zero => rfl
  | succ fuel =>
      cases fuel with
      | zero => rfl
      | succ fuel =>
          cases fuel with
          | zero => rfl
          | succ fuel =>
              cases fuel with
              | zero => rfl
              | succ fuel =>
                  cases fuel with
                  | zero => rfl
                  | succ fuel =>
                      cases fuel with
                      | zero => rfl
                      | succ fuel =>
                          exact loopingCode_diverges _ _ fuel

theorem invalidFunctionDivergence_source : FDiverges ⟨.eval invalidFunctionDivergence, .nil, []⟩ :=
  (cpsTransform_divergence_iff invalidFunctionDivergence).mpr invalidFunctionDivergence_target

theorem invalidFunctionLiteral_target_stuck :
    CPSStuck .nil (cpsTransform (.app (.int 0) (.int 1))) := ⟨2, rfl⟩

theorem invalidClosureIndex_target_stuck :
    CPSStuck .nil (cpsTransform (.app (.lam (.var 1)) (.int 0))) := ⟨4, rfl⟩

theorem invalidClosureIndex_source_stuck :
    FStuck ⟨.eval (.app (.lam (.var 1)) (.int 0)), .nil, []⟩ :=
  (cpsTransform_stuck_iff _).mpr invalidClosureIndex_target_stuck

end Continuance
