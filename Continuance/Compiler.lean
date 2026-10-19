import Continuance.Language

namespace Continuance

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
