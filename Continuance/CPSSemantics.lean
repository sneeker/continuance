import Continuance.Syntax

namespace Continuance

inductive Control where
  | eval : TExpr → Control
  | ret : Nat → Control
  deriving Repr, DecidableEq

inductive Frame where
  | addLeft : TExpr → Env → Frame
  | addRight : Nat → Frame
  | bindBody : TExpr → Env → Frame
  | restore : Env → Frame
  | branch : TExpr → TExpr → Env → Frame
  deriving Repr, DecidableEq

structure Config where
  control : Control
  env : Env
  kont : List Frame
  deriving Repr, DecidableEq

inductive Step : Config → Config → Prop where
  | int (env : Env) (kont : List Frame) (value : Nat) :
      Step ⟨.eval (.int value), env, kont⟩ ⟨.ret value, env, kont⟩
  | var (env : Env) (kont : List Frame) (index value : Nat)
      (found : lookup env index = some value) :
      Step ⟨.eval (.var index), env, kont⟩ ⟨.ret value, env, kont⟩
  | add (env : Env) (kont : List Frame) (left right : TExpr) :
      Step ⟨.eval (.primAdd left right), env, kont⟩
        ⟨.eval left, env, .addLeft right env :: kont⟩
  | addLeft (env savedEnv : Env) (kont : List Frame) (right : TExpr)
      (value : Nat) :
      Step ⟨.ret value, env, .addLeft right savedEnv :: kont⟩
        ⟨.eval right, savedEnv, .addRight value :: kont⟩
  | addRight (env : Env) (kont : List Frame) (left right : Nat) :
      Step ⟨.ret right, env, .addRight left :: kont⟩
        ⟨.ret (left + right), env, kont⟩
  | bind (env : Env) (kont : List Frame) (bound body : TExpr) :
      Step ⟨.eval (.bind bound body), env, kont⟩
        ⟨.eval bound, env, .bindBody body env :: kont⟩
  | bindBody (env savedEnv : Env) (kont : List Frame) (body : TExpr)
      (value : Nat) :
      Step ⟨.ret value, env, .bindBody body savedEnv :: kont⟩
        ⟨.eval body, value :: savedEnv, .restore savedEnv :: kont⟩
  | restore (env savedEnv : Env) (kont : List Frame) (value : Nat) :
      Step ⟨.ret value, env, .restore savedEnv :: kont⟩
        ⟨.ret value, savedEnv, kont⟩
  | branchZero (env : Env) (kont : List Frame) (test yes no : TExpr) :
      Step ⟨.eval (.branchZero test yes no), env, kont⟩
        ⟨.eval test, env, .branch yes no env :: kont⟩
  | branchTrue (env savedEnv : Env) (kont : List Frame)
      (yes no : TExpr) (value : Nat) (nonzero : value ≠ 0) :
      Step ⟨.ret value, env, .branch yes no savedEnv :: kont⟩
        ⟨.eval no, savedEnv, kont⟩
  | branchFalse (env savedEnv : Env) (kont : List Frame) (yes no : TExpr) :
      Step ⟨.ret 0, env, .branch yes no savedEnv :: kont⟩
        ⟨.eval yes, savedEnv, kont⟩

inductive Steps : Config → Config → Prop where
  | refl (config : Config) : Steps config config
  | tail {first middle last : Config}
      (step : Step first middle) (rest : Steps middle last) :
      Steps first last

theorem Steps.trans {first middle last : Config}
    (left : Steps first middle) (right : Steps middle last) :
    Steps first last := by
  induction left generalizing last with
  | refl => exact right
  | tail step _ ih => exact .tail step (ih right)

def Terminates (config : Config) (value : Nat) : Prop :=
  ∃ env, Steps config ⟨.ret value, env, []⟩

end Continuance
