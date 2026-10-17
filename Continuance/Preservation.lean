import Continuance.Simulation

namespace Continuance

theorem semantic_preservation (evaluation : Eval env expr value) :
    Terminates (cps expr env) value :=
  termination evaluation

end Continuance
