import Continuance.Divergence
import Continuance.Typing

namespace Continuance

def CPSOutcomesEquivalent (env : CPSEnv) (first second : CPSExpr) : Prop :=
  (∀ value, CPSBigEval env first value ↔ CPSBigEval env second value) ∧
    (CPSStuck env first ↔ CPSStuck env second) ∧ (CPSDiverges env first ↔ CPSDiverges env second)

theorem cpsStep_preserves_outcomes
    (step : ∀ fuel, evalCPSResult (fuel + 1) env first = evalCPSResult fuel env second) :
    CPSOutcomesEquivalent env first second := by
  refine ⟨?_, ?_, cpsDiverges_step step⟩
  · intro value
    rw [cpsBigEval_iff_halted, cpsBigEval_iff_halted]
    constructor
    · rintro ⟨fuel, runs⟩
      cases fuel with
      | zero => cases runs
      | succ fuel => exact ⟨fuel, by simpa only [step] using runs⟩
    · rintro ⟨fuel, runs⟩
      exact ⟨fuel + 1, by rw [step]; exact runs⟩
  · constructor
    · rintro ⟨fuel, runs⟩
      cases fuel with
      | zero => cases runs
      | succ fuel => exact ⟨fuel, by simpa only [step] using runs⟩
    · rintro ⟨fuel, runs⟩
      exact ⟨fuel + 1, by rw [step]; exact runs⟩

def CPSAtom.numeric (types : Nat → Option FType) : CPSAtom → Bool
  | .int _ => true
  | .var name => decide (types name = some .nat)
  | .halt => false

def CPSNumericEnvironment (types : Nat → Option FType) (env : CPSEnv) : Prop :=
  ∀ name, types name = some .nat → ∃ value, cpsLookup env name = some (.nat value)

theorem cpsAtom_numeric_sound (environment : CPSNumericEnvironment types env)
    (valid : atom.numeric types = true) : ∃ value, cpsAtomValue env atom = some (.nat value) := by
  cases atom with
  | int value => exact ⟨value, rfl⟩
  | var name => exact environment name (by simpa [CPSAtom.numeric] using valid)
  | halt => cases valid

def elideGuard (types : Nat → Option FType) (atom : CPSAtom) (body : CPSExpr) : CPSExpr :=
  if atom.numeric types then body else cpsGuard atom body

theorem elideGuard_correct (environment : CPSNumericEnvironment types env) :
    CPSOutcomesEquivalent env (cpsGuard atom body) (elideGuard types atom body) := by
  by_cases numeric : atom.numeric types = true
  · obtain ⟨value, found⟩ := cpsAtom_numeric_sound environment numeric
    simpa [elideGuard, numeric] using
      (cpsStep_preserves_outcomes (fun fuel => evalCPSResult_guard_nat (fuel := fuel) found))
  · simp only [elideGuard, numeric, Bool.false_eq_true, if_false]
    exact ⟨fun _ => Iff.rfl, Iff.rfl, Iff.rfl⟩

end Continuance
