import Continuance.Preservation

namespace Continuance

theorem source_termination_preserved
    (evaluation : Eval env expr value) :
    ∃ targetValue, Terminates (cps expr env) targetValue ∧ targetValue = value :=
  ⟨value, semantic_preservation evaluation, rfl⟩

end Continuance
