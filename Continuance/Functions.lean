import Continuance.Syntax

namespace Continuance

inductive FExpr where
  | var : Nat → FExpr
  | int : Nat → FExpr
  | add : FExpr → FExpr → FExpr
  | letE : FExpr → FExpr → FExpr
  | ifZero : FExpr → FExpr → FExpr → FExpr
  | lam : FExpr → FExpr
  | app : FExpr → FExpr → FExpr
  | letRec : FExpr → FExpr → FExpr
  deriving Repr, DecidableEq

inductive FTExpr where
  | var : Nat → FTExpr
  | int : Nat → FTExpr
  | primAdd : FTExpr → FTExpr → FTExpr
  | bind : FTExpr → FTExpr → FTExpr
  | branchZero : FTExpr → FTExpr → FTExpr → FTExpr
  | funAbs : FTExpr → FTExpr
  | funApp : FTExpr → FTExpr → FTExpr
  | bindRec : FTExpr → FTExpr → FTExpr
  deriving Repr, DecidableEq

def ftranslate : FExpr → FTExpr
  | .var index => .var index
  | .int value => .int value
  | .add left right => .primAdd (ftranslate left) (ftranslate right)
  | .letE bound body => .bind (ftranslate bound) (ftranslate body)
  | .ifZero test yes no =>
      .branchZero (ftranslate test) (ftranslate yes) (ftranslate no)
  | .lam body => .funAbs (ftranslate body)
  | .app fn arg => .funApp (ftranslate fn) (ftranslate arg)
  | .letRec fn body => .bindRec (ftranslate fn) (ftranslate body)

def funtranslate : FTExpr → FExpr
  | .var index => .var index
  | .int value => .int value
  | .primAdd left right => .add (funtranslate left) (funtranslate right)
  | .bind bound body => .letE (funtranslate bound) (funtranslate body)
  | .branchZero test yes no =>
      .ifZero (funtranslate test) (funtranslate yes) (funtranslate no)
  | .funAbs body => .lam (funtranslate body)
  | .funApp fn arg => .app (funtranslate fn) (funtranslate arg)
  | .bindRec fn body => .letRec (funtranslate fn) (funtranslate body)

@[simp] theorem funtranslate_ftranslate (expr : FExpr) :
    funtranslate (ftranslate expr) = expr := by
  induction expr <;> simp [ftranslate, funtranslate, *]

@[simp] theorem ftranslate_funtranslate (expr : FTExpr) :
    ftranslate (funtranslate expr) = expr := by
  induction expr <;> simp [ftranslate, funtranslate, *]

mutual
  inductive FValue where
    | nat : Nat → FValue
    | closure : FExpr → FEnv → FValue
    | recClosure : FExpr → FEnv → FValue

  inductive FEnv where
    | nil : FEnv
    | cons : FValue → FEnv → FEnv
end

mutual
  inductive FTValue where
    | nat : Nat → FTValue
    | closure : FTExpr → FTEnv → FTValue
    | recClosure : FTExpr → FTEnv → FTValue

  inductive FTEnv where
    | nil : FTEnv
    | cons : FTValue → FTEnv → FTEnv
end

def fLookup : FEnv → Nat → Option FValue
  | .nil, _ => none
  | .cons value _, 0 => some value
  | .cons _ rest, index + 1 => fLookup rest index

def ftLookup : FTEnv → Nat → Option FTValue
  | .nil, _ => none
  | .cons value _, 0 => some value
  | .cons _ rest, index + 1 => ftLookup rest index

mutual
  def mapFValue : FValue → FTValue
    | .nat value => .nat value
    | .closure body env => .closure (ftranslate body) (mapFEnv env)
    | .recClosure body env => .recClosure (ftranslate body) (mapFEnv env)

  def mapFEnv : FEnv → FTEnv
    | .nil => .nil
    | .cons value rest => .cons (mapFValue value) (mapFEnv rest)
end

@[simp] theorem ftLookup_mapFEnv (env : FEnv) (index : Nat) :
    ftLookup (mapFEnv env) index = Option.map mapFValue (fLookup env index) := by
  induction index generalizing env with
  | zero => cases env <;> rfl
  | succ index ih =>
      cases env with
      | nil => rfl
      | cons value rest => exact ih rest

inductive FEval : FEnv → FExpr → FValue → Prop where
  | int (env : FEnv) (value : Nat) :
      FEval env (.int value) (.nat value)
  | var (env : FEnv) (index : Nat) (value : FValue)
      (found : fLookup env index = some value) :
      FEval env (.var index) value
  | add (env : FEnv) (left right : FExpr) (leftValue rightValue : Nat)
      (leftEval : FEval env left (.nat leftValue))
      (rightEval : FEval env right (.nat rightValue)) :
      FEval env (.add left right) (.nat (leftValue + rightValue))
  | letE (env : FEnv) (bound body : FExpr) (boundValue result : FValue)
      (boundEval : FEval env bound boundValue)
      (bodyEval : FEval (.cons boundValue env) body result) :
      FEval env (.letE bound body) result
  | ifZero (env : FEnv) (test yes no : FExpr) (result : FValue)
      (testEval : FEval env test (.nat 0))
      (branchEval : FEval env yes result) :
      FEval env (.ifZero test yes no) result
  | ifNonzero (env : FEnv) (test yes no : FExpr) (value : Nat)
      (result : FValue) (testEval : FEval env test (.nat value))
      (nonzero : value ≠ 0) (branchEval : FEval env no result) :
      FEval env (.ifZero test yes no) result
  | lam (env : FEnv) (body : FExpr) :
      FEval env (.lam body) (.closure body env)
  | appClosure (env : FEnv) (fn arg body : FExpr) (captured : FEnv)
      (argument : FValue) (result : FValue)
      (fnEval : FEval env fn (.closure body captured))
      (argEval : FEval env arg argument)
      (bodyEval : FEval (.cons argument captured) body result) :
      FEval env (.app fn arg) result
  | appRecClosure (env : FEnv) (fn arg body : FExpr) (captured : FEnv)
      (argument result : FValue)
      (fnEval : FEval env fn (.recClosure body captured))
      (argEval : FEval env arg argument)
      (bodyEval :
        FEval (.cons argument (.cons (.recClosure body captured) captured))
          body result) :
      FEval env (.app fn arg) result
  | letRec (env : FEnv) (fn body : FExpr) (result : FValue)
      (bodyEval :
        FEval (.cons (.recClosure fn env) env) body result) :
      FEval env (.letRec fn body) result

inductive FTEval : FTEnv → FTExpr → FTValue → Prop where
  | int (env : FTEnv) (value : Nat) :
      FTEval env (.int value) (.nat value)
  | var (env : FTEnv) (index : Nat) (value : FTValue)
      (found : ftLookup env index = some value) :
      FTEval env (.var index) value
  | add (env : FTEnv) (left right : FTExpr) (leftValue rightValue : Nat)
      (leftEval : FTEval env left (.nat leftValue))
      (rightEval : FTEval env right (.nat rightValue)) :
      FTEval env (.primAdd left right) (.nat (leftValue + rightValue))
  | letE (env : FTEnv) (bound body : FTExpr) (boundValue result : FTValue)
      (boundEval : FTEval env bound boundValue)
      (bodyEval : FTEval (.cons boundValue env) body result) :
      FTEval env (.bind bound body) result
  | ifZero (env : FTEnv) (test yes no : FTExpr) (result : FTValue)
      (testEval : FTEval env test (.nat 0))
      (branchEval : FTEval env yes result) :
      FTEval env (.branchZero test yes no) result
  | ifNonzero (env : FTEnv) (test yes no : FTExpr) (value : Nat)
      (result : FTValue) (testEval : FTEval env test (.nat value))
      (nonzero : value ≠ 0) (branchEval : FTEval env no result) :
      FTEval env (.branchZero test yes no) result
  | lam (env : FTEnv) (body : FTExpr) :
      FTEval env (.funAbs body) (.closure body env)
  | appClosure (env : FTEnv) (fn arg body : FTExpr) (captured : FTEnv)
      (argument : FTValue) (result : FTValue)
      (fnEval : FTEval env fn (.closure body captured))
      (argEval : FTEval env arg argument)
      (bodyEval : FTEval (.cons argument captured) body result) :
      FTEval env (.funApp fn arg) result
  | appRecClosure (env : FTEnv) (fn arg body : FTExpr) (captured : FTEnv)
      (argument result : FTValue)
      (fnEval : FTEval env fn (.recClosure body captured))
      (argEval : FTEval env arg argument)
      (bodyEval :
        FTEval (.cons argument (.cons (.recClosure body captured) captured))
          body result) :
      FTEval env (.funApp fn arg) result
  | letRec (env : FTEnv) (fn body : FTExpr) (result : FTValue)
      (bodyEval :
        FTEval (.cons (.recClosure fn env) env) body result) :
      FTEval env (.bindRec fn body) result

theorem fsemantic_preservation (evaluation : FEval env expr value) :
    FTEval (mapFEnv env) (ftranslate expr) (mapFValue value) := by
  induction evaluation with
  | int env value => exact .int (mapFEnv env) value
  | var env index value found =>
      exact .var (mapFEnv env) index (mapFValue value)
        (by simpa using congrArg (Option.map mapFValue) found)
  | add env left right leftValue rightValue leftEval rightEval ihLeft ihRight =>
      exact .add (mapFEnv env) (ftranslate left) (ftranslate right)
        leftValue rightValue ihLeft ihRight
  | letE env bound body boundValue result boundEval bodyEval ihBound ihBody =>
      exact .letE (mapFEnv env) (ftranslate bound) (ftranslate body)
        (mapFValue boundValue) (mapFValue result) ihBound ihBody
  | ifZero env test yes no result testEval branchEval ihTest ihBranch =>
      exact .ifZero (mapFEnv env) (ftranslate test) (ftranslate yes)
        (ftranslate no) (mapFValue result) ihTest ihBranch
  | ifNonzero env test yes no value result testEval nonzero branchEval
      ihTest ihBranch =>
      exact .ifNonzero (mapFEnv env) (ftranslate test) (ftranslate yes)
        (ftranslate no) value (mapFValue result) ihTest nonzero ihBranch
  | lam env body =>
      exact .lam (mapFEnv env) (ftranslate body)
  | appClosure env fn arg body captured argument result fnEval argEval
      bodyEval ihFn ihArg ihBody =>
      exact .appClosure (mapFEnv env) (ftranslate fn) (ftranslate arg)
        (ftranslate body) (mapFEnv captured) (mapFValue argument)
        (mapFValue result) ihFn ihArg ihBody
  | appRecClosure env fn arg body captured argument result fnEval argEval
      bodyEval ihFn ihArg ihBody =>
      exact .appRecClosure (mapFEnv env) (ftranslate fn) (ftranslate arg)
        (ftranslate body) (mapFEnv captured) (mapFValue argument)
        (mapFValue result) ihFn ihArg ihBody
  | letRec env fn body result bodyEval ihBody =>
      exact .letRec (mapFEnv env) (ftranslate fn) (ftranslate body)
        (mapFValue result) ihBody

inductive FControl where
  | eval : FExpr → FControl
  | ret : FValue → FControl

inductive FFrame where
  | addLeft : FExpr → FEnv → FFrame
  | addRight : Nat → FFrame
  | bindBody : FExpr → FEnv → FFrame
  | restore : FEnv → FFrame
  | branch : FExpr → FExpr → FEnv → FFrame
  | appFunction : FExpr → FEnv → FFrame
  | appArgument : FValue → FEnv → FFrame

structure FConfig where
  control : FControl
  env : FEnv
  kont : List FFrame

inductive FStep : FConfig → FConfig → Prop where
  | int (env : FEnv) (kont : List FFrame) (value : Nat) :
      FStep ⟨.eval (.int value), env, kont⟩
        ⟨.ret (.nat value), env, kont⟩
  | var (env : FEnv) (kont : List FFrame) (index : Nat)
      (value : FValue) (found : fLookup env index = some value) :
      FStep ⟨.eval (.var index), env, kont⟩ ⟨.ret value, env, kont⟩
  | add (env : FEnv) (kont : List FFrame) (left right : FExpr) :
      FStep ⟨.eval (.add left right), env, kont⟩
        ⟨.eval left, env, .addLeft right env :: kont⟩
  | addLeft (env savedEnv : FEnv) (kont : List FFrame)
      (right : FExpr) (value : Nat) :
      FStep ⟨.ret (.nat value), env, .addLeft right savedEnv :: kont⟩
        ⟨.eval right, savedEnv, .addRight value :: kont⟩
  | addRight (env : FEnv) (kont : List FFrame) (left right : Nat) :
      FStep ⟨.ret (.nat right), env, .addRight left :: kont⟩
        ⟨.ret (.nat (left + right)), env, kont⟩
  | letE (env : FEnv) (kont : List FFrame) (bound body : FExpr) :
      FStep ⟨.eval (.letE bound body), env, kont⟩
        ⟨.eval bound, env, .bindBody body env :: kont⟩
  | bindBody (env savedEnv : FEnv) (kont : List FFrame)
      (body : FExpr) (value : FValue) :
      FStep ⟨.ret value, env, .bindBody body savedEnv :: kont⟩
        ⟨.eval body, .cons value savedEnv, .restore savedEnv :: kont⟩
  | restore (env savedEnv : FEnv) (kont : List FFrame) (value : FValue) :
      FStep ⟨.ret value, env, .restore savedEnv :: kont⟩
        ⟨.ret value, savedEnv, kont⟩
  | branchZero (env : FEnv) (kont : List FFrame)
      (test yes no : FExpr) :
      FStep ⟨.eval (.ifZero test yes no), env, kont⟩
        ⟨.eval test, env, .branch yes no env :: kont⟩
  | branchFalse (env savedEnv : FEnv) (kont : List FFrame)
      (yes no : FExpr) :
      FStep ⟨.ret (.nat 0), env, .branch yes no savedEnv :: kont⟩
        ⟨.eval yes, savedEnv, kont⟩
  | branchTrue (env savedEnv : FEnv) (kont : List FFrame)
      (yes no : FExpr) (value : Nat) (nonzero : value ≠ 0) :
      FStep ⟨.ret (.nat value), env, .branch yes no savedEnv :: kont⟩
        ⟨.eval no, savedEnv, kont⟩
  | lam (env : FEnv) (kont : List FFrame) (body : FExpr) :
      FStep ⟨.eval (.lam body), env, kont⟩
        ⟨.ret (.closure body env), env, kont⟩
  | app (env : FEnv) (kont : List FFrame) (fn arg : FExpr) :
      FStep ⟨.eval (.app fn arg), env, kont⟩
        ⟨.eval fn, env, .appFunction arg env :: kont⟩
  | appFunction (env callerEnv : FEnv) (kont : List FFrame)
      (arg : FExpr) (fnValue : FValue) :
      FStep ⟨.ret fnValue, env, .appFunction arg callerEnv :: kont⟩
        ⟨.eval arg, callerEnv, .appArgument fnValue callerEnv :: kont⟩
  | appClosure (env callerEnv : FEnv) (kont : List FFrame)
      (body : FExpr) (captured : FEnv) (argument : FValue) :
      FStep ⟨.ret argument, env,
          .appArgument (.closure body captured) callerEnv :: kont⟩
        ⟨.eval body, .cons argument captured, .restore callerEnv :: kont⟩
  | appRecClosure (env callerEnv : FEnv) (kont : List FFrame)
      (body : FExpr) (captured : FEnv) (argument : FValue) :
      FStep ⟨.ret argument, env,
          .appArgument (.recClosure body captured) callerEnv :: kont⟩
        ⟨.eval body,
          .cons argument (.cons (.recClosure body captured) captured),
          .restore callerEnv :: kont⟩
  | letRec (env : FEnv) (kont : List FFrame) (fn body : FExpr) :
      FStep ⟨.eval (.letRec fn body), env, kont⟩
        ⟨.eval body, .cons (.recClosure fn env) env, .restore env :: kont⟩

inductive FSteps : FConfig → FConfig → Prop where
  | refl (config : FConfig) : FSteps config config
  | tail {first middle last : FConfig}
      (step : FStep first middle) (rest : FSteps middle last) :
      FSteps first last

def FTrace : Nat → FConfig → Prop
  | 0, _ => True
  | count + 1, config =>
      ∃ next, FStep config next ∧ FTrace count next

def FDiverges (config : FConfig) : Prop :=
  ∀ count, FTrace count config

inductive FTControl where
  | eval : FTExpr → FTControl
  | ret : FTValue → FTControl

inductive FTFrame where
  | addLeft : FTExpr → FTEnv → FTFrame
  | addRight : Nat → FTFrame
  | bindBody : FTExpr → FTEnv → FTFrame
  | restore : FTEnv → FTFrame
  | branch : FTExpr → FTExpr → FTEnv → FTFrame
  | appFunction : FTExpr → FTEnv → FTFrame
  | appArgument : FTValue → FTEnv → FTFrame

structure FTConfig where
  control : FTControl
  env : FTEnv
  kont : List FTFrame

inductive FTStep : FTConfig → FTConfig → Prop where
  | int (env : FTEnv) (kont : List FTFrame) (value : Nat) :
      FTStep ⟨.eval (.int value), env, kont⟩
        ⟨.ret (.nat value), env, kont⟩
  | var (env : FTEnv) (kont : List FTFrame) (index : Nat)
      (value : FTValue) (found : ftLookup env index = some value) :
      FTStep ⟨.eval (.var index), env, kont⟩ ⟨.ret value, env, kont⟩
  | add (env : FTEnv) (kont : List FTFrame) (left right : FTExpr) :
      FTStep ⟨.eval (.primAdd left right), env, kont⟩
        ⟨.eval left, env, .addLeft right env :: kont⟩
  | addLeft (env savedEnv : FTEnv) (kont : List FTFrame)
      (right : FTExpr) (value : Nat) :
      FTStep ⟨.ret (.nat value), env, .addLeft right savedEnv :: kont⟩
        ⟨.eval right, savedEnv, .addRight value :: kont⟩
  | addRight (env : FTEnv) (kont : List FTFrame) (left right : Nat) :
      FTStep ⟨.ret (.nat right), env, .addRight left :: kont⟩
        ⟨.ret (.nat (left + right)), env, kont⟩
  | letE (env : FTEnv) (kont : List FTFrame) (bound body : FTExpr) :
      FTStep ⟨.eval (.bind bound body), env, kont⟩
        ⟨.eval bound, env, .bindBody body env :: kont⟩
  | bindBody (env savedEnv : FTEnv) (kont : List FTFrame)
      (body : FTExpr) (value : FTValue) :
      FTStep ⟨.ret value, env, .bindBody body savedEnv :: kont⟩
        ⟨.eval body, .cons value savedEnv, .restore savedEnv :: kont⟩
  | restore (env savedEnv : FTEnv) (kont : List FTFrame) (value : FTValue) :
      FTStep ⟨.ret value, env, .restore savedEnv :: kont⟩
        ⟨.ret value, savedEnv, kont⟩
  | branchZero (env : FTEnv) (kont : List FTFrame)
      (test yes no : FTExpr) :
      FTStep ⟨.eval (.branchZero test yes no), env, kont⟩
        ⟨.eval test, env, .branch yes no env :: kont⟩
  | branchFalse (env savedEnv : FTEnv) (kont : List FTFrame)
      (yes no : FTExpr) :
      FTStep ⟨.ret (.nat 0), env, .branch yes no savedEnv :: kont⟩
        ⟨.eval yes, savedEnv, kont⟩
  | branchTrue (env savedEnv : FTEnv) (kont : List FTFrame)
      (yes no : FTExpr) (value : Nat) (nonzero : value ≠ 0) :
      FTStep ⟨.ret (.nat value), env, .branch yes no savedEnv :: kont⟩
        ⟨.eval no, savedEnv, kont⟩
  | lam (env : FTEnv) (kont : List FTFrame) (body : FTExpr) :
      FTStep ⟨.eval (.funAbs body), env, kont⟩
        ⟨.ret (.closure body env), env, kont⟩
  | app (env : FTEnv) (kont : List FTFrame) (fn arg : FTExpr) :
      FTStep ⟨.eval (.funApp fn arg), env, kont⟩
        ⟨.eval fn, env, .appFunction arg env :: kont⟩
  | appFunction (env callerEnv : FTEnv) (kont : List FTFrame)
      (arg : FTExpr) (fnValue : FTValue) :
      FTStep ⟨.ret fnValue, env, .appFunction arg callerEnv :: kont⟩
        ⟨.eval arg, callerEnv, .appArgument fnValue callerEnv :: kont⟩
  | appClosure (env callerEnv : FTEnv) (kont : List FTFrame)
      (body : FTExpr) (captured : FTEnv) (argument : FTValue) :
      FTStep ⟨.ret argument, env,
          .appArgument (.closure body captured) callerEnv :: kont⟩
        ⟨.eval body, .cons argument captured, .restore callerEnv :: kont⟩
  | appRecClosure (env callerEnv : FTEnv) (kont : List FTFrame)
      (body : FTExpr) (captured : FTEnv) (argument : FTValue) :
      FTStep ⟨.ret argument, env,
          .appArgument (.recClosure body captured) callerEnv :: kont⟩
        ⟨.eval body,
          .cons argument (.cons (.recClosure body captured) captured),
          .restore callerEnv :: kont⟩
  | letRec (env : FTEnv) (kont : List FTFrame) (fn body : FTExpr) :
      FTStep ⟨.eval (.bindRec fn body), env, kont⟩
        ⟨.eval body, .cons (.recClosure fn env) env, .restore env :: kont⟩

inductive FTSteps : FTConfig → FTConfig → Prop where
  | refl (config : FTConfig) : FTSteps config config
  | tail {first middle last : FTConfig}
      (step : FTStep first middle) (rest : FTSteps middle last) :
      FTSteps first last

def FTTrace : Nat → FTConfig → Prop
  | 0, _ => True
  | count + 1, config =>
      ∃ next, FTStep config next ∧ FTTrace count next

def FTDiverges (config : FTConfig) : Prop :=
  ∀ count, FTTrace count config

def mapFFrame : FFrame → FTFrame
  | .addLeft right env => .addLeft (ftranslate right) (mapFEnv env)
  | .addRight value => .addRight value
  | .bindBody body env => .bindBody (ftranslate body) (mapFEnv env)
  | .restore env => .restore (mapFEnv env)
  | .branch yes no env =>
      .branch (ftranslate yes) (ftranslate no) (mapFEnv env)
  | .appFunction arg env => .appFunction (ftranslate arg) (mapFEnv env)
  | .appArgument fn env => .appArgument (mapFValue fn) (mapFEnv env)

def mapFConfig (config : FConfig) : FTConfig :=
  { control := match config.control with
      | .eval expr => .eval (ftranslate expr)
      | .ret value => .ret (mapFValue value)
    env := mapFEnv config.env
    kont := config.kont.map mapFFrame }

theorem fstep_translates {first next : FConfig} (step : FStep first next) :
    FTStep (mapFConfig first) (mapFConfig next) := by
  cases step with
  | int env kont value =>
      exact .int (mapFEnv env) (kont.map mapFFrame) value
  | var env kont index value found =>
      exact .var (mapFEnv env) (kont.map mapFFrame) index
        (mapFValue value) (by
          rw [ftLookup_mapFEnv]
          exact congrArg (Option.map mapFValue) found)
  | add env kont left right =>
      exact .add (mapFEnv env) (kont.map mapFFrame)
        (ftranslate left) (ftranslate right)
  | addLeft env savedEnv kont right value =>
      exact .addLeft (mapFEnv env) (mapFEnv savedEnv)
        (kont.map mapFFrame) (ftranslate right) value
  | addRight env kont left right =>
      exact .addRight (mapFEnv env) (kont.map mapFFrame) left right
  | letE env kont bound body =>
      exact .letE (mapFEnv env) (kont.map mapFFrame)
        (ftranslate bound) (ftranslate body)
  | bindBody env savedEnv kont body value =>
      exact .bindBody (mapFEnv env) (mapFEnv savedEnv)
        (kont.map mapFFrame) (ftranslate body) (mapFValue value)
  | restore env savedEnv kont value =>
      exact .restore (mapFEnv env) (mapFEnv savedEnv)
        (kont.map mapFFrame) (mapFValue value)
  | branchZero env kont test yes no =>
      exact .branchZero (mapFEnv env) (kont.map mapFFrame)
        (ftranslate test) (ftranslate yes) (ftranslate no)
  | branchFalse env savedEnv kont yes no =>
      exact .branchFalse (mapFEnv env) (mapFEnv savedEnv)
        (kont.map mapFFrame) (ftranslate yes) (ftranslate no)
  | branchTrue env savedEnv kont yes no value nonzero =>
      exact .branchTrue (mapFEnv env) (mapFEnv savedEnv)
        (kont.map mapFFrame) (ftranslate yes) (ftranslate no) value nonzero
  | lam env kont body =>
      exact .lam (mapFEnv env) (kont.map mapFFrame) (ftranslate body)
  | app env kont fn arg =>
      exact .app (mapFEnv env) (kont.map mapFFrame)
        (ftranslate fn) (ftranslate arg)
  | appFunction env callerEnv kont arg fnValue =>
      exact .appFunction (mapFEnv env) (mapFEnv callerEnv)
        (kont.map mapFFrame) (ftranslate arg) (mapFValue fnValue)
  | appClosure env callerEnv kont body captured argument =>
      exact .appClosure (mapFEnv env) (mapFEnv callerEnv)
        (kont.map mapFFrame) (ftranslate body) (mapFEnv captured)
        (mapFValue argument)
  | appRecClosure env callerEnv kont body captured argument =>
      exact .appRecClosure (mapFEnv env) (mapFEnv callerEnv)
        (kont.map mapFFrame) (ftranslate body) (mapFEnv captured)
        (mapFValue argument)
  | letRec env kont fn body =>
      exact .letRec (mapFEnv env) (kont.map mapFFrame)
        (ftranslate fn) (ftranslate body)

theorem fsteps_translates {first last : FConfig}
    (steps : FSteps first last) :
    FTSteps (mapFConfig first) (mapFConfig last) := by
  induction steps with
  | refl => exact .refl _
  | tail step _ ih => exact .tail (fstep_translates step) ih

theorem ftrace_translates {count : Nat} {config : FConfig}
    (trace : FTrace count config) :
    FTTrace count (mapFConfig config) := by
  induction count generalizing config with
  | zero => trivial
  | succ count ih =>
      rcases trace with ⟨next, step, rest⟩
      exact ⟨mapFConfig next, fstep_translates step, ih rest⟩

theorem divergence_preservation {config : FConfig}
    (diverges : FDiverges config) :
    FTDiverges (mapFConfig config) := by
  intro count
  exact ftrace_translates (diverges count)

def identityApplication : FExpr :=
  .app (.lam (.var 0)) (.int 7)

theorem identityApplication_eval :
    FEval FEnv.nil identityApplication (.nat 7) := by
  unfold identityApplication
  exact .appClosure FEnv.nil (.lam (.var 0)) (.int 7) (.var 0)
    FEnv.nil (.nat 7) (.nat 7)
    (.lam FEnv.nil (.var 0))
    (.int FEnv.nil 7)
    (.var (.cons (.nat 7) FEnv.nil) 0 (.nat 7) rfl)

theorem identityApplication_preserved :
    FTEval FTEnv.nil (ftranslate identityApplication) (.nat 7) :=
  fsemantic_preservation identityApplication_eval

def recursiveApplication : FExpr :=
  .letRec (.var 0) (.app (.var 0) (.int 9))

theorem recursiveApplication_eval :
    FEval FEnv.nil recursiveApplication (.nat 9) := by
  unfold recursiveApplication
  exact .letRec FEnv.nil (.var 0) (.app (.var 0) (.int 9)) (.nat 9)
    (.appRecClosure
      (.cons (.recClosure (.var 0) FEnv.nil) FEnv.nil)
      (.var 0) (.int 9) (.var 0) FEnv.nil (.nat 9) (.nat 9)
      (.var _ 0 _ rfl)
      (.int _ 9)
      (.var
        (.cons (.nat 9)
          (.cons (.recClosure (.var 0) FEnv.nil) FEnv.nil))
        0 (.nat 9) rfl))

theorem recursiveApplication_preserved :
    FTEval FTEnv.nil (ftranslate recursiveApplication) (.nat 9) :=
  fsemantic_preservation recursiveApplication_eval

def closureCapture : FExpr :=
  .letE (.int 2)
    (.app (.lam (.add (.var 0) (.var 1))) (.int 5))

theorem closureCapture_eval :
    FEval FEnv.nil closureCapture (.nat 7) := by
  unfold closureCapture
  exact .letE FEnv.nil (.int 2)
    (.app (.lam (.add (.var 0) (.var 1))) (.int 5))
    (.nat 2) (.nat 7)
    (.int FEnv.nil 2)
    (.appClosure (.cons (.nat 2) FEnv.nil)
      (.lam (.add (.var 0) (.var 1))) (.int 5)
      (.add (.var 0) (.var 1)) (.cons (.nat 2) FEnv.nil)
      (.nat 5) (.nat 7)
      (.lam (.cons (.nat 2) FEnv.nil) (.add (.var 0) (.var 1)))
      (.int (.cons (.nat 2) FEnv.nil) 5)
      (.add (.cons (.nat 5) (.cons (.nat 2) FEnv.nil))
        (.var 0) (.var 1) 5 2
        (.var _ 0 (.nat 5) rfl)
        (.var _ 1 (.nat 2) rfl)))

theorem closureCapture_preserved :
    FTEval FTEnv.nil (ftranslate closureCapture) (.nat 7) :=
  fsemantic_preservation closureCapture_eval

inductive CPSAtom where
  | var : Nat → CPSAtom
  | int : Nat → CPSAtom
  | halt : CPSAtom
  deriving Repr, DecidableEq

inductive CPSExpr where
  | jump : CPSAtom → CPSAtom → CPSExpr
  | letVal : Nat → CPSAtom → CPSExpr → CPSExpr
  | letAdd : Nat → CPSAtom → CPSAtom → CPSExpr → CPSExpr
  | branchZero : CPSAtom → CPSExpr → CPSExpr → CPSExpr
  | letFun : Nat → Nat → Nat → CPSExpr → CPSExpr → CPSExpr
  | letRecFun : Nat → Nat → Nat → CPSExpr → CPSExpr → CPSExpr
  | apply : CPSAtom → CPSAtom → CPSAtom → CPSExpr
  | letCont : Nat → Nat → CPSExpr → CPSExpr → CPSExpr
  deriving Repr, DecidableEq

mutual
  inductive CPSValue where
    | nat : Nat → CPSValue
    | closure : Nat → Nat → CPSExpr → CPSEnv → CPSValue
    | recClosure : Nat → Nat → Nat → CPSExpr → CPSEnv → CPSValue
    | continuation : Nat → CPSExpr → CPSEnv → CPSValue
    | halt : CPSValue
    deriving Repr

  inductive CPSEnv where
    | nil : CPSEnv
    | bind : Nat → CPSValue → CPSEnv → CPSEnv
    deriving Repr
end

def cpsLookup : CPSEnv → Nat → Option CPSValue
  | .nil, _ => none
  | .bind name value rest, index =>
      if name = index then some value else cpsLookup rest index

def cpsAtomValue (env : CPSEnv) : CPSAtom → Option CPSValue
  | .var name => cpsLookup env name
  | .int value => some (.nat value)
  | .halt => some .halt

def evalCPS : Nat → CPSEnv → CPSExpr → Option CPSValue
  | 0, _, _ => none
  | fuel + 1, env, expr =>
      match expr with
      | .jump kont value =>
          match cpsAtomValue env kont, cpsAtomValue env value with
          | some .halt, some result => some result
          | some (.continuation parameter body captured), some result =>
              evalCPS fuel (.bind parameter result captured) body
          | _, _ => none
      | .letVal name atom body =>
          match cpsAtomValue env atom with
          | some value => evalCPS fuel (.bind name value env) body
          | none => none
      | .letAdd name left right body =>
          match cpsAtomValue env left, cpsAtomValue env right with
          | some (.nat leftValue), some (.nat rightValue) =>
              evalCPS fuel (.bind name (.nat (leftValue + rightValue)) env) body
          | _, _ => none
      | .branchZero test yes no =>
          match cpsAtomValue env test with
          | some (.nat 0) => evalCPS fuel env yes
          | some (.nat (_ + 1)) => evalCPS fuel env no
          | _ => none
      | .letFun name argument kont body next =>
          evalCPS fuel
            (.bind name (.closure argument kont body env) env) next
      | .letRecFun name argument kont body next =>
          evalCPS fuel
            (.bind name (.recClosure name argument kont body env) env) next
      | .apply fn argument kont =>
          match cpsAtomValue env fn, cpsAtomValue env argument,
              cpsAtomValue env kont with
          | some (.closure argName kontName body captured), some argValue,
              some kontValue =>
              evalCPS fuel
                (.bind argName argValue
                  (.bind kontName kontValue captured)) body
          | some (.recClosure fnName argName kontName body captured),
              some argValue, some kontValue =>
              evalCPS fuel
                (.bind argName argValue
                  (.bind fnName (.recClosure fnName argName kontName body captured)
                    (.bind kontName kontValue captured))) body
          | _, _, _ => none
      | .letCont name parameter body next =>
          evalCPS fuel
            (.bind name (.continuation parameter body env) env) next

def cpsGuard (atom : CPSAtom) (body : CPSExpr) : CPSExpr :=
  .branchZero atom body body

def cpsCompile (expr : FExpr) (vars : List Nat) (supply : Nat)
    (k : CPSAtom → Nat → CPSExpr) : CPSExpr :=
  match expr with
  | .var index =>
      match vars[index]? with
      | some name => k (.var name) supply
      | none => .jump (.int 0) (.int 0)
  | .int value => k (.int value) supply
  | .add left right =>
      cpsCompile left vars supply (fun leftAtom supply =>
        cpsGuard leftAtom (cpsCompile right vars supply (fun rightAtom supply =>
          .letAdd supply leftAtom rightAtom
            (k (.var supply) (supply + 1)))))
  | .letE bound body =>
      cpsCompile bound vars supply (fun boundAtom supply =>
        .letVal supply boundAtom
          (cpsCompile body (supply :: vars) (supply + 1) k))
  | .ifZero test yes no =>
      cpsCompile test vars supply (fun testAtom supply =>
        .branchZero testAtom
          (cpsCompile yes vars supply k)
          (cpsCompile no vars supply k))
  | .lam body =>
      let fnName := supply
      let argName := supply + 1
      let kontName := supply + 2
      let bodyCode :=
        cpsCompile body (argName :: vars) (supply + 3)
          (fun value _ => .jump (.var kontName) value)
      .letFun fnName argName kontName bodyCode
        (k (.var fnName) (supply + 3))
  | .app fn arg =>
      cpsCompile fn vars supply (fun fnAtom supply =>
        cpsCompile arg vars supply (fun argAtom supply =>
          let kontName := supply
          let paramName := supply + 1
          .letCont kontName paramName
            (k (.var paramName) (supply + 2))
            (.apply fnAtom argAtom (.var kontName))))
  | .letRec fn body =>
      let fnName := supply
      let argName := supply + 1
      let kontName := supply + 2
      let fnCode :=
        cpsCompile fn (argName :: fnName :: vars) (supply + 3)
          (fun value _ => .jump (.var kontName) value)
      .letRecFun fnName argName kontName fnCode
        (cpsCompile body (fnName :: vars) (supply + 3) k)

def cpsTransform (expr : FExpr) : CPSExpr :=
  cpsCompile expr [] 0 (fun value _ => .jump .halt value)

def identityFunction : FExpr :=
  .lam (.var 0)

def applyIdentity : FExpr :=
  .app identityFunction (.int 7)

def recursiveIdentity : FExpr :=
  .letRec (.var 1) (.app (.var 0) (.int 9))

theorem identityCPS_result :
    evalCPS 100 CPSEnv.nil (cpsTransform identityApplication) =
      some (.nat 7) := by
  rfl

theorem recursiveCPS_result :
    evalCPS 100 CPSEnv.nil (cpsTransform recursiveApplication) =
      some (.nat 9) := by
  rfl

theorem closureCaptureCPS_result :
    evalCPS 200 CPSEnv.nil (cpsTransform closureCapture) =
      some (.nat 7) := by
  rfl

def cpsControlExample : FExpr :=
  .letE (.add (.int 2) (.int 3))
    (.ifZero (.var 0) (.int 100) (.add (.var 0) (.int 4)))

theorem cpsControlExample_eval :
    FEval FEnv.nil cpsControlExample (.nat 9) := by
  unfold cpsControlExample
  exact .letE FEnv.nil (.add (.int 2) (.int 3))
    (.ifZero (.var 0) (.int 100) (.add (.var 0) (.int 4)))
    (.nat 5) (.nat 9)
    (.add FEnv.nil (.int 2) (.int 3) 2 3
      (.int FEnv.nil 2) (.int FEnv.nil 3))
    (.ifNonzero (.cons (.nat 5) FEnv.nil)
      (.var 0) (.int 100) (.add (.var 0) (.int 4)) 5 (.nat 9)
      (.var _ 0 (.nat 5) rfl) (by decide)
      (.add (.cons (.nat 5) FEnv.nil) (.var 0) (.int 4) 5 4
        (.var _ 0 (.nat 5) rfl) (.int _ 4)))

theorem cpsControlExample_preserved :
    FTEval FTEnv.nil (ftranslate cpsControlExample) (.nat 9) :=
  fsemantic_preservation cpsControlExample_eval

theorem cpsControlExampleCPS_result :
    evalCPS 200 CPSEnv.nil (cpsTransform cpsControlExample) =
      some (.nat 9) := by
  rfl

#eval cpsTransform applyIdentity
#eval cpsTransform recursiveIdentity
#eval cpsTransform recursiveApplication
#eval cpsTransform closureCapture
#eval cpsTransform cpsControlExample
#eval repr (evalCPS 100 CPSEnv.nil (cpsTransform applyIdentity))
#eval repr (evalCPS 100 CPSEnv.nil (cpsTransform recursiveApplication))
#eval repr (evalCPS 200 CPSEnv.nil (cpsTransform closureCapture))
#eval repr (evalCPS 200 CPSEnv.nil (cpsTransform cpsControlExample))

end Continuance
