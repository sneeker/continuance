import Continuance.Termination

namespace Continuance

def exampleExpr : Expr :=
  .letE (.int 0)
    (.ifZero (.add (.var 0) (.int 0))
      (.add (.var 0) (.int 4))
      (.int 99))

theorem exampleEval : Eval [] exampleExpr 4 := by
  unfold exampleExpr
  refine Eval.letE [] (.int 0)
    (.ifZero (.add (.var 0) (.int 0))
      (.add (.var 0) (.int 4)) (.int 99)) 0 4
    (Eval.int [] 0) ?_
  refine Eval.ifZero [0] (.add (.var 0) (.int 0))
    (.add (.var 0) (.int 4)) (.int 99) 4 ?_ ?_
  · exact Eval.add [0] (.var 0) (.int 0) 0 0
      (Eval.var [0] 0 0 rfl) (Eval.int [0] 0)
  · simpa using Eval.add [0] (.var 0) (.int 4) 0 4
      (Eval.var [0] 0 0 rfl) (Eval.int [0] 4)

theorem exampleTerminates : Terminates (cps exampleExpr) 4 :=
  semantic_preservation exampleEval

theorem exampleReflects :
    SourceTerminates ⟨.eval exampleExpr, [], []⟩ 4 :=
  termination_reflects exampleTerminates

def nestedExpr : Expr :=
  .add (.letE (.int 2) (.add (.var 0) (.int 1))) (.int 4)

theorem nestedEval : Eval [] nestedExpr 7 := by
  unfold nestedExpr
  exact Eval.add [] (.letE (.int 2) (.add (.var 0) (.int 1))) (.int 4) 3 4
    (Eval.letE [] (.int 2) (.add (.var 0) (.int 1)) 2 3
      (Eval.int [] 2)
      (Eval.add [2] (.var 0) (.int 1) 2 1
        (Eval.var [2] 0 2 rfl) (Eval.int [2] 1)))
    (Eval.int [] 4)

theorem nestedTerminates : Terminates (cps nestedExpr) 7 :=
  semantic_preservation nestedEval

def nonzeroBranchExpr : Expr :=
  .ifZero (.int 1) (.int 8) (.int 13)

theorem nonzeroBranchEval : Eval [] nonzeroBranchExpr 13 := by
  unfold nonzeroBranchExpr
  exact Eval.ifNonzero [] (.int 1) (.int 8) (.int 13) 1 13
    (Eval.int [] 1) (Nat.succ_ne_zero 0) (Eval.int [] 13)

theorem nonzeroBranchTerminates :
    Terminates (cps nonzeroBranchExpr) 13 :=
  semantic_preservation nonzeroBranchEval

#eval cps exampleExpr
#eval cps nestedExpr
#eval cps nonzeroBranchExpr

end Continuance
