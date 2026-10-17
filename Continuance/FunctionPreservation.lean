import Continuance.FunctionSimulation

namespace Continuance

theorem function_semantic_preservation
    (evaluation : FEval env expr value) :
    FTEval (mapFEnv env) (ftranslate expr) (mapFValue value) :=
  fsemantic_preservation evaluation

theorem function_machine_preservation
    (evaluation : FEval env expr value) :
    FTTerminates
      ⟨.eval (ftranslate expr), mapFEnv env, []⟩
      (mapFValue value) :=
  function_termination_preservation evaluation

theorem function_machine_divergence_preservation
    (diverges : FDiverges config) :
    FTDiverges (mapFConfig config) :=
  divergence_preservation diverges

end Continuance
