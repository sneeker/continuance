import Continuance.Syntax

namespace Continuance

inductive Eval : Env → Expr → Nat → Prop where
  | int (env : Env) (value : Nat) : Eval env (.int value) value
  | var (env : Env) (index value : Nat)
      (found : lookup env index = some value) : Eval env (.var index) value
  | add (env : Env) (left right : Expr) (leftValue rightValue : Nat)
      (leftEval : Eval env left leftValue)
      (rightEval : Eval env right rightValue) :
      Eval env (.add left right) (leftValue + rightValue)
  | letE (env : Env) (bound body : Expr) (boundValue result : Nat)
      (boundEval : Eval env bound boundValue)
      (bodyEval : Eval (boundValue :: env) body result) :
      Eval env (.letE bound body) result
  | ifZero (env : Env) (test yes no : Expr) (result : Nat)
      (testEval : Eval env test 0)
      (branchEval : Eval env yes result) :
      Eval env (.ifZero test yes no) result
  | ifNonzero (env : Env) (test yes no : Expr) (testValue result : Nat)
      (testEval : Eval env test testValue)
      (nonzero : testValue ≠ 0)
      (branchEval : Eval env no result) :
      Eval env (.ifZero test yes no) result

inductive SourceControl where
  | eval : Expr → SourceControl
  | ret : Nat → SourceControl
  deriving Repr, DecidableEq

inductive SourceFrame where
  | addLeft : Expr → Env → SourceFrame
  | addRight : Nat → SourceFrame
  | bindBody : Expr → Env → SourceFrame
  | restore : Env → SourceFrame
  | branch : Expr → Expr → Env → SourceFrame
  deriving Repr, DecidableEq

structure SourceConfig where
  control : SourceControl
  env : Env
  kont : List SourceFrame
  deriving Repr, DecidableEq

inductive SourceStep : SourceConfig → SourceConfig → Prop where
  | int (env : Env) (kont : List SourceFrame) (value : Nat) :
      SourceStep ⟨.eval (.int value), env, kont⟩ ⟨.ret value, env, kont⟩
  | var (env : Env) (kont : List SourceFrame) (index value : Nat)
      (found : lookup env index = some value) :
      SourceStep ⟨.eval (.var index), env, kont⟩ ⟨.ret value, env, kont⟩
  | add (env : Env) (kont : List SourceFrame) (left right : Expr) :
      SourceStep ⟨.eval (.add left right), env, kont⟩
        ⟨.eval left, env, .addLeft right env :: kont⟩
  | addLeft (env savedEnv : Env) (kont : List SourceFrame) (right : Expr)
      (value : Nat) :
      SourceStep ⟨.ret value, env, .addLeft right savedEnv :: kont⟩
        ⟨.eval right, savedEnv, .addRight value :: kont⟩
  | addRight (env : Env) (kont : List SourceFrame) (left right : Nat) :
      SourceStep ⟨.ret right, env, .addRight left :: kont⟩
        ⟨.ret (left + right), env, kont⟩
  | bind (env : Env) (kont : List SourceFrame) (bound body : Expr) :
      SourceStep ⟨.eval (.letE bound body), env, kont⟩
        ⟨.eval bound, env, .bindBody body env :: kont⟩
  | bindBody (env savedEnv : Env) (kont : List SourceFrame) (body : Expr)
      (value : Nat) :
      SourceStep ⟨.ret value, env, .bindBody body savedEnv :: kont⟩
        ⟨.eval body, value :: savedEnv, .restore savedEnv :: kont⟩
  | restore (env savedEnv : Env) (kont : List SourceFrame) (value : Nat) :
      SourceStep ⟨.ret value, env, .restore savedEnv :: kont⟩
        ⟨.ret value, savedEnv, kont⟩
  | branchZero (env : Env) (kont : List SourceFrame)
      (test yes no : Expr) :
      SourceStep ⟨.eval (.ifZero test yes no), env, kont⟩
        ⟨.eval test, env, .branch yes no env :: kont⟩
  | branchTrue (env savedEnv : Env) (kont : List SourceFrame)
      (yes no : Expr) (value : Nat) (nonzero : value ≠ 0) :
      SourceStep ⟨.ret value, env, .branch yes no savedEnv :: kont⟩
        ⟨.eval no, savedEnv, kont⟩
  | branchFalse (env savedEnv : Env) (kont : List SourceFrame)
      (yes no : Expr) :
      SourceStep ⟨.ret 0, env, .branch yes no savedEnv :: kont⟩
        ⟨.eval yes, savedEnv, kont⟩

inductive SourceSteps : SourceConfig → SourceConfig → Prop where
  | refl (config : SourceConfig) : SourceSteps config config
  | tail {first middle last : SourceConfig}
      (step : SourceStep first middle) (rest : SourceSteps middle last) :
      SourceSteps first last

theorem SourceSteps.trans {first middle last : SourceConfig}
    (left : SourceSteps first middle) (right : SourceSteps middle last) :
    SourceSteps first last := by
  induction left generalizing last with
  | refl => exact right
  | tail step _ ih => exact .tail step (ih right)

def SourceTerminates (config : SourceConfig) (value : Nat) : Prop :=
  ∃ env, SourceSteps config ⟨.ret value, env, []⟩

end Continuance
