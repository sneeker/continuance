import Continuance.CPSCompilerPreservation

namespace Continuance

inductive CPSResult where
  | exhausted
  | stuck
  | halted : CPSValue → CPSResult

def CPSResult.value : CPSResult → Option CPSValue
  | .halted value => some value
  | _ => none

def evalCPSResult : Nat → CPSEnv → CPSExpr → CPSResult
  | 0, _, _ => .exhausted
  | fuel + 1, env, expr =>
      match expr with
      | .jump kont value =>
          match cpsAtomValue env kont, cpsAtomValue env value with
          | some .halt, some result => .halted result
          | some (.continuation parameter body captured), some result =>
              evalCPSResult fuel (.bind parameter result captured) body
          | _, _ => .stuck
      | .letVal name atom body =>
          match cpsAtomValue env atom with
          | some value => evalCPSResult fuel (.bind name value env) body
          | none => .stuck
      | .letAdd name left right body =>
          match cpsAtomValue env left, cpsAtomValue env right with
          | some (.nat leftValue), some (.nat rightValue) =>
              evalCPSResult fuel (.bind name (.nat (leftValue + rightValue)) env) body
          | _, _ => .stuck
      | .branchZero test yes no =>
          match cpsAtomValue env test with
          | some (.nat 0) => evalCPSResult fuel env yes
          | some (.nat (_ + 1)) => evalCPSResult fuel env no
          | _ => .stuck
      | .letFun name argument kont body next =>
          evalCPSResult fuel
            (.bind name (.closure argument kont body env) env) next
      | .letRecFun name argument kont body next =>
          evalCPSResult fuel
            (.bind name (.recClosure name argument kont body env) env) next
      | .apply fn argument kont =>
          match cpsAtomValue env fn, cpsAtomValue env argument,
              cpsAtomValue env kont with
          | some (.closure argName kontName body captured), some argValue,
              some kontValue =>
              evalCPSResult fuel
                (.bind argName argValue
                  (.bind kontName kontValue captured)) body
          | some (.recClosure fnName argName kontName body captured),
              some argValue, some kontValue =>
              evalCPSResult fuel
                (.bind argName argValue
                  (.bind fnName (.recClosure fnName argName kontName body captured)
                    (.bind kontName kontValue captured))) body
          | _, _, _ => .stuck
      | .letCont name parameter body next =>
          evalCPSResult fuel
            (.bind name (.continuation parameter body env) env) next

theorem evalCPSResult_value (fuel : Nat) (env : CPSEnv) (expr : CPSExpr) :
    (evalCPSResult fuel env expr).value = evalCPS fuel env expr := by
  induction fuel generalizing env expr with
  | zero => rfl
  | succ fuel ih =>
      cases expr <;> simp only [evalCPSResult, evalCPS]
      all_goals first
        | exact ih _ _
        | repeat' (split <;> simp_all [CPSResult.value])

theorem evalCPSResult_mono {fuel more : Nat} {env : CPSEnv} {expr : CPSExpr}
    (finished : evalCPSResult fuel env expr ≠ .exhausted) (enough : fuel ≤ more) :
    evalCPSResult more env expr = evalCPSResult fuel env expr := by
  induction fuel generalizing more env expr with
  | zero => exact False.elim (finished rfl)
  | succ fuel ih =>
      cases more with
      | zero => omega
      | succ more =>
          have enough : fuel ≤ more := by omega
          cases expr <;> simp only [evalCPSResult] at finished ⊢
          all_goals repeat' split at finished
          all_goals simp_all

def CPSDiverges (env : CPSEnv) (expr : CPSExpr) : Prop :=
  ∀ fuel, evalCPSResult fuel env expr = .exhausted

def CPSStuck (env : CPSEnv) (expr : CPSExpr) : Prop :=
  ∃ fuel, evalCPSResult fuel env expr = .stuck


theorem evalCPSResult_finished_unique {left right : Nat} {env : CPSEnv}
    {expr : CPSExpr}
    (leftFinished : evalCPSResult left env expr ≠ .exhausted)
    (rightFinished : evalCPSResult right env expr ≠ .exhausted) :
    evalCPSResult left env expr = evalCPSResult right env expr := by
  exact (evalCPSResult_mono leftFinished (Nat.le_max_left left right)).symm.trans
    (evalCPSResult_mono rightFinished (Nat.le_max_right left right))

theorem cpsStuck_neverReturns (stuck : CPSStuck env expr) :
    CPSNeverReturns env expr := by
  obtain ⟨bound, stopped⟩ := stuck
  intro fuel
  rw [← evalCPSResult_value]
  cases result : evalCPSResult fuel env expr with
  | exhausted => rfl
  | stuck => rfl
  | halted value =>
      have equal := evalCPSResult_finished_unique
        (show evalCPSResult bound env expr ≠ .exhausted by rw [stopped]; intro h; cases h)
        (show evalCPSResult fuel env expr ≠ .exhausted by rw [result]; intro h; cases h)
      rw [stopped, result] at equal
      cases equal

theorem cpsDiverges_neverReturns (diverges : CPSDiverges env expr) :
    CPSNeverReturns env expr := by
  intro fuel
  rw [← evalCPSResult_value, diverges fuel]
  rfl

theorem cpsNeverReturns_iff_diverges_or_stuck (env : CPSEnv) (expr : CPSExpr) :
    CPSNeverReturns env expr ↔ CPSDiverges env expr ∨ CPSStuck env expr := by
  classical
  constructor
  · intro neverReturns
    by_cases stuck : CPSStuck env expr
    · exact Or.inr stuck
    · left
      intro fuel
      cases result : evalCPSResult fuel env expr with
      | exhausted => rfl
      | stuck => exact False.elim (stuck ⟨fuel, result⟩)
      | halted value =>
          have erased := evalCPSResult_value fuel env expr
          rw [result, neverReturns fuel] at erased
          cases erased
  · intro outcome
    exact outcome.elim cpsDiverges_neverReturns cpsStuck_neverReturns

theorem cpsDiverges_not_stuck (diverges : CPSDiverges env expr) :
    ¬ CPSStuck env expr := by
  rintro ⟨fuel, stopped⟩
  rw [diverges fuel] at stopped
  cases stopped

theorem cpsTransform_terminating_not_stuck
    (evaluation : FEval FEnv.nil expr value) :
    ¬ CPSStuck CPSEnv.nil (cpsTransform expr) := by
  intro stuck
  exact cpsTransform_neverReturns_implies_noSourceEvaluation
    (cpsStuck_neverReturns stuck) ⟨value, evaluation⟩

theorem cpsTransform_terminating_not_diverging
    (evaluation : FEval FEnv.nil expr value) :
    ¬ CPSDiverges CPSEnv.nil (cpsTransform expr) := by
  intro diverges
  exact cpsTransform_neverReturns_implies_noSourceEvaluation
    (cpsDiverges_neverReturns diverges) ⟨value, evaluation⟩

def invalidBinding : FExpr := .letE (.int 7) (.var 1)

theorem invalidBinding_source_stuck :
    ¬ ∃ value, FEval FEnv.nil invalidBinding value := by
  rintro ⟨value, evaluation⟩
  cases evaluation with
  | letE env bound body boundValue result boundEval bodyEval =>
      cases boundEval
      cases bodyEval with
      | var env index value found => cases found

theorem invalidBinding_target_stuck :
    CPSStuck CPSEnv.nil (cpsTransform invalidBinding) := by
  exact ⟨2, rfl⟩


theorem cpsCompile_unbound_stuck
    (missing : vars[index]? = none) (env : CPSEnv)
    (supply : Nat) (continuation : CPSAtom → Nat → CPSExpr) :
    CPSStuck env (cpsCompile (.var index) vars supply continuation) := by
  refine ⟨1, ?_⟩
  simp [cpsCompile, missing, evalCPSResult, cpsAtomValue]

theorem cpsBigEval_iff_halted (env : CPSEnv) (expr : CPSExpr) (value : CPSValue) :
    CPSBigEval env expr value ↔
      ∃ fuel, evalCPSResult fuel env expr = .halted value := by
  rw [cpsBigEval_iff_fuelEvaluation]
  constructor
  · rintro ⟨fuel, runs⟩
    refine ⟨fuel, ?_⟩
    rw [← evalCPSResult_value] at runs
    cases result : evalCPSResult fuel env expr <;>
      simp_all [CPSResult.value]
  · rintro ⟨fuel, runs⟩
    exact ⟨fuel, by rw [← evalCPSResult_value, runs]; rfl⟩

theorem cpsDiverges_iff_noResult_and_not_stuck (env : CPSEnv) (expr : CPSExpr) :
    CPSDiverges env expr ↔
      (¬ ∃ value, CPSBigEval env expr value) ∧ ¬ CPSStuck env expr := by
  constructor
  · intro diverges
    exact ⟨(cpsNeverReturns_iff_noBigEval env expr).mp
      (cpsDiverges_neverReturns diverges), cpsDiverges_not_stuck diverges⟩
  · rintro ⟨noResult, notStuck⟩
    have neverReturns := (cpsNeverReturns_iff_noBigEval env expr).mpr noResult
    exact ((cpsNeverReturns_iff_diverges_or_stuck env expr).mp neverReturns).resolve_right
      notStuck

end Continuance
