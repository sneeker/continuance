import Continuance.Functions

namespace Continuance

def recursiveAddBody : FExpr :=
  .add (.var 0) (.var 2)

def recursiveAddCalls : FExpr :=
  .add
    (.app (.var 0) (.int 1))
    (.app (.var 0) (.int 2))

def closedNestedRecursiveCalls : FExpr :=
  .letE (.int 10)
    (.letRec recursiveAddBody recursiveAddCalls)

def recursiveAddCapturedEnv : FEnv :=
  .cons (.nat 10) .nil

def recursiveAddClosure : FValue :=
  .recClosure recursiveAddBody recursiveAddCapturedEnv

def recursiveAddEnv : FEnv :=
  .cons recursiveAddClosure recursiveAddCapturedEnv

theorem recursiveAddBody_eval (argument : Nat) :
    FEval
      (.cons (.nat argument) recursiveAddEnv)
      recursiveAddBody
      (.nat (argument + 10)) := by
  unfold recursiveAddBody recursiveAddEnv recursiveAddClosure
    recursiveAddCapturedEnv
  exact .add _ _ _ argument 10
    (.var _ 0 _ rfl)
    (.var _ 2 _ rfl)

theorem recursiveAddCall_eval (argument : Nat) :
    FEval recursiveAddEnv (.app (.var 0) (.int argument))
      (.nat (argument + 10)) := by
  exact .appRecClosure recursiveAddEnv (.var 0) (.int argument)
    recursiveAddBody recursiveAddCapturedEnv
    (.nat argument) (.nat (argument + 10))
    (.var _ 0 _ rfl)
    (.int _ argument)
    (recursiveAddBody_eval argument)

theorem closedNestedRecursiveCalls_source :
    FEval FEnv.nil closedNestedRecursiveCalls (.nat 23) := by
  unfold closedNestedRecursiveCalls recursiveAddCalls
  exact .letE FEnv.nil (.int 10)
    (.letRec recursiveAddBody
      (.add
        (.app (.var 0) (.int 1))
        (.app (.var 0) (.int 2))))
    (.nat 10) (.nat 23)
    (.int FEnv.nil 10)
    (.letRec recursiveAddCapturedEnv recursiveAddBody
      (.add
        (.app (.var 0) (.int 1))
        (.app (.var 0) (.int 2)))
      (.nat 23)
      (.add recursiveAddEnv
        (.app (.var 0) (.int 1))
        (.app (.var 0) (.int 2))
        11 12
        (by simpa using recursiveAddCall_eval 1)
        (by simpa using recursiveAddCall_eval 2)))

theorem closedNestedRecursiveCalls_cps :
    evalCPS 300 CPSEnv.nil (cpsTransform closedNestedRecursiveCalls) =
      some (.nat 23) := by
  rfl

inductive CPSNamesBelow : CPSEnv → Nat → Prop where
  | nil (supply : Nat) : CPSNamesBelow .nil supply
  | bind (name : Nat) (value : CPSValue) (rest : CPSEnv)
      (supply : Nat) (nameBelow : name < supply)
      (restBelow : CPSNamesBelow rest supply) :
      CPSNamesBelow (.bind name value rest) supply

def varsBelow (vars : List Nat) (supply : Nat) : Prop :=
  ∀ name, name ∈ vars → name < supply

mutual
  inductive CPSValueRel : FValue → CPSValue → Prop where
    | nat (value : Nat) :
        CPSValueRel (.nat value) (.nat value)
    | closure (body : FExpr) (sourceEnv : FEnv) (targetEnv : CPSEnv)
        (argName kontName supply : Nat) (vars : List Nat)
        (argNameEq : argName = supply + 1)
        (kontNameEq : kontName = supply + 2)
        (envNamesBelow : CPSNamesBelow targetEnv supply)
        (namesBelow : varsBelow vars supply)
        (captured : FEnvCPSRel sourceEnv targetEnv vars) :
        CPSValueRel (.closure body sourceEnv)
          (.closure argName kontName
            (cpsCompile body (argName :: vars) (supply + 3)
              (fun value _ => .jump (.var kontName) value))
            targetEnv)
    | recClosure (body : FExpr) (sourceEnv : FEnv) (targetEnv : CPSEnv)
        (fnName argName kontName supply : Nat) (vars : List Nat)
        (fnNameEq : fnName = supply)
        (argNameEq : argName = supply + 1)
        (kontNameEq : kontName = supply + 2)
        (envNamesBelow : CPSNamesBelow targetEnv supply)
        (namesBelow : varsBelow vars supply)
        (captured : FEnvCPSRel sourceEnv targetEnv vars) :
        CPSValueRel (.recClosure body sourceEnv)
          (.recClosure fnName argName kontName
            (cpsCompile body (argName :: fnName :: vars) (supply + 3)
              (fun value _ => .jump (.var kontName) value))
            targetEnv)

  inductive FEnvCPSRel : FEnv → CPSEnv → List Nat → Prop where
    | nil (targetEnv : CPSEnv) :
        FEnvCPSRel .nil targetEnv []
    | cons (value : FValue) (sourceEnv : FEnv) (targetEnv : CPSEnv)
        (targetValue : CPSValue) (name : Nat) (vars : List Nat)
        (fresh : name ∉ vars)
        (valueRel : CPSValueRel value targetValue)
        (restRel : FEnvCPSRel sourceEnv targetEnv vars) :
        FEnvCPSRel (.cons value sourceEnv)
          (.bind name targetValue targetEnv) (name :: vars)
    | skip (sourceEnv : FEnv) (targetEnv : CPSEnv)
        (targetName : Nat) (targetValue : CPSValue) (vars : List Nat)
        (fresh : targetName ∉ vars)
        (restRel : FEnvCPSRel sourceEnv targetEnv vars) :
        FEnvCPSRel sourceEnv
          (.bind targetName targetValue targetEnv) vars
end

theorem cpsNamesBelow_mono
    (namesBelow : CPSNamesBelow env supply)
    (le : supply ≤ nextSupply) :
    CPSNamesBelow env nextSupply := by
  induction namesBelow with
  | nil supply => exact .nil nextSupply
  | bind name value rest supply nameBelow restBelow ih =>
      exact .bind name value rest nextSupply
        (Nat.lt_of_lt_of_le nameBelow le) (ih le)

theorem varsBelow_mono
    (below : varsBelow vars supply) (le : supply ≤ nextSupply) :
    varsBelow vars nextSupply := by
  intro name member
  exact Nat.lt_of_lt_of_le (below name member) le

theorem varsBelow_cons (vars : List Nat) (supply : Nat)
    (below : varsBelow vars supply) :
    varsBelow (supply :: vars) (supply + 1) := by
  intro name member
  simp only [List.mem_cons] at member
  rcases member with equal | member
  · subst name
    omega
  · exact Nat.lt_trans (below name member) (Nat.lt_succ_self supply)

mutual
theorem cpsValueRel_trivial (related : CPSValueRel sourceValue targetValue) :
    True := by
  cases related <;> trivial

theorem fEnvCPSRel_lookup
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (found : fLookup sourceEnv index = some sourceValue) :
    ∃ targetValue,
      cpsLookup targetEnv (vars.getD index 0) = some targetValue ∧
      CPSValueRel sourceValue targetValue ∧
      vars.getD index 0 ∈ vars := by
  cases related with
  | nil targetEnv =>
      simp [fLookup] at found
  | cons value sourceEnv targetEnv targetValue name vars fresh valueRel
      restRel =>
      cases index with
      | zero =>
          simp only [fLookup] at found
          cases found
          exact ⟨targetValue, by simp [cpsLookup],
            valueRel, by simp⟩
      | succ index =>
          have tailFound : fLookup sourceEnv index = some sourceValue := by
            simpa [fLookup] using found
          obtain ⟨targetValue', lookup', valueRel', inVars⟩ :=
            fEnvCPSRel_lookup restRel tailFound
          have nameNe : name ≠ vars[index]?.getD 0 := by
            intro equal
            apply fresh
            change vars[index]?.getD 0 ∈ vars at inVars
            rw [← equal] at inVars
            exact inVars
          change cpsLookup targetEnv (vars[index]?.getD 0) =
            some targetValue' at lookup'
          refine ⟨targetValue', ?_, valueRel', ?_⟩
          · have getName :
                (name :: vars).getD (index + 1) 0 = vars.getD index 0 := by
              simp
            rw [getName]
            simp [cpsLookup, nameNe, lookup']
          · simpa using List.mem_cons_of_mem name inVars
  | skip sourceEnv targetEnv targetName targetValue vars fresh restRel =>
      obtain ⟨targetValue', lookup', valueRel', inVars⟩ :=
        fEnvCPSRel_lookup restRel found
      have nameNe : targetName ≠ vars[index]?.getD 0 := by
        intro equal
        apply fresh
        change vars[index]?.getD 0 ∈ vars at inVars
        rw [← equal] at inVars
        exact inVars
      change cpsLookup targetEnv (vars[index]?.getD 0) =
        some targetValue' at lookup'
      refine ⟨targetValue', ?_, valueRel', inVars⟩
      change cpsLookup (.bind targetName targetValue targetEnv)
        (vars.getD index 0) = some targetValue'
      simp [cpsLookup, nameNe, lookup']
end

theorem fEnvCPSRel_index
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (found : fLookup sourceEnv index = some sourceValue) :
    ∃ name, vars[index]? = some name := by
  cases related with
  | nil => simp [fLookup] at found
  | cons value sourceEnv targetEnv targetValue name vars fresh valueRel restRel =>
      cases index with
      | zero => exact ⟨name, rfl⟩
      | succ index =>
          simpa using fEnvCPSRel_index restRel
            (show fLookup sourceEnv index = some sourceValue from found)
  | skip sourceEnv targetEnv targetName targetValue vars fresh restRel =>
      exact fEnvCPSRel_index restRel found

theorem fEnvCPSRel_var
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (found : fLookup sourceEnv index = some sourceValue) :
    ∃ targetValue,
      cpsAtomValue targetEnv (.var (vars.getD index 0)) = some targetValue ∧
      CPSValueRel sourceValue targetValue := by
  obtain ⟨targetValue, lookup, valueRel, _⟩ :=
    fEnvCPSRel_lookup related found
  exact ⟨targetValue, lookup, valueRel⟩

theorem cps_lambda_value_rel
    (captured : FEnvCPSRel sourceEnv targetEnv vars)
    (body : FExpr) (supply : Nat)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply) :
    CPSValueRel (.closure body sourceEnv)
      (.closure (supply + 1) (supply + 2)
        (cpsCompile body ((supply + 1) :: vars) (supply + 3)
          (fun value _ => .jump (.var (supply + 2)) value))
        targetEnv) :=
  .closure body sourceEnv targetEnv (supply + 1) (supply + 2)
    supply vars rfl rfl envNamesBelow namesBelow captured

theorem cps_recClosure_value_rel
    (captured : FEnvCPSRel sourceEnv targetEnv vars)
    (body : FExpr) (supply : Nat)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply) :
    CPSValueRel (.recClosure body sourceEnv)
      (.recClosure supply (supply + 1) (supply + 2)
        (cpsCompile body ((supply + 1) :: supply :: vars) (supply + 3)
          (fun value _ => .jump (.var (supply + 2)) value))
        targetEnv) :=
  .recClosure body sourceEnv targetEnv supply (supply + 1) (supply + 2)
    supply vars rfl rfl rfl envNamesBelow namesBelow captured

theorem fEnvCPSRel_bindValue
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (valueRel : CPSValueRel value targetValue)
    (fresh : name ∉ vars) :
    FEnvCPSRel (.cons value sourceEnv)
      (.bind name targetValue targetEnv) (name :: vars) :=
  .cons value sourceEnv targetEnv targetValue name vars fresh valueRel related

theorem fEnvCPSRel_bindLambda
    (captured : FEnvCPSRel sourceEnv targetEnv vars)
    (body : FExpr) (supply : Nat) (fresh : supply ∉ vars)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply) :
    FEnvCPSRel
      (.cons (.closure body sourceEnv) sourceEnv)
      (.bind supply
        (.closure (supply + 1) (supply + 2)
          (cpsCompile body ((supply + 1) :: vars) (supply + 3)
            (fun value _ => .jump (.var (supply + 2)) value))
          targetEnv)
        targetEnv)
      (supply :: vars) :=
  fEnvCPSRel_bindValue captured
    (cps_lambda_value_rel captured body supply envNamesBelow namesBelow)
    fresh

theorem fEnvCPSRel_bindRecClosure
    (captured : FEnvCPSRel sourceEnv targetEnv vars)
    (body : FExpr) (supply : Nat) (fresh : supply ∉ vars)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply) :
    FEnvCPSRel
      (.cons (.recClosure body sourceEnv) sourceEnv)
      (.bind supply
        (.recClosure supply (supply + 1) (supply + 2)
          (cpsCompile body ((supply + 1) :: supply :: vars) (supply + 3)
            (fun value _ => .jump (.var (supply + 2)) value))
          targetEnv)
        targetEnv)
      (supply :: vars) :=
  fEnvCPSRel_bindValue captured
    (cps_recClosure_value_rel captured body supply envNamesBelow namesBelow)
    fresh

theorem fEnvCPSRel_closureCall
    (captured : FEnvCPSRel sourceEnv targetEnv vars)
    (argumentRel : CPSValueRel argument targetArgument)
    (argFresh : argName ∉ vars) (kontFresh : kontName ∉ vars) :
    FEnvCPSRel (.cons argument sourceEnv)
      (.bind argName targetArgument
        (.bind kontName targetKont targetEnv))
      (argName :: vars) := by
  have withKont :
      FEnvCPSRel sourceEnv (.bind kontName targetKont targetEnv) vars :=
    .skip sourceEnv targetEnv kontName targetKont vars kontFresh captured
  exact .cons argument sourceEnv (.bind kontName targetKont targetEnv)
    targetArgument argName vars argFresh argumentRel withKont

theorem fEnvCPSRel_recClosureCall
    (captured : FEnvCPSRel sourceEnv targetEnv vars)
    (selfRel : CPSValueRel (.recClosure body sourceEnv) targetSelf)
    (argumentRel : CPSValueRel argument targetArgument)
    (fnName argName kontName : Nat) (targetKont : CPSValue)
    (fnFresh : fnName ∉ vars) (argFresh : argName ∉ fnName :: vars)
    (kontFresh : kontName ∉ vars) :
    FEnvCPSRel
      (.cons argument (.cons (.recClosure body sourceEnv) sourceEnv))
      (.bind argName targetArgument
        (.bind fnName targetSelf (.bind kontName targetKont targetEnv)))
      (argName :: fnName :: vars) := by
  have withKont :
      FEnvCPSRel sourceEnv (.bind kontName targetKont targetEnv) vars :=
    .skip sourceEnv targetEnv kontName targetKont vars kontFresh captured
  have withSelf :
      FEnvCPSRel (.cons (.recClosure body sourceEnv) sourceEnv)
        (.bind fnName targetSelf (.bind kontName targetKont targetEnv))
        (fnName :: vars) :=
    .cons (.recClosure body sourceEnv) sourceEnv
      (.bind kontName targetKont targetEnv) targetSelf fnName vars
      fnFresh selfRel withKont
  exact .cons argument (.cons (.recClosure body sourceEnv) sourceEnv)
    (.bind fnName targetSelf (.bind kontName targetKont targetEnv))
    targetArgument argName (fnName :: vars) argFresh argumentRel withSelf

theorem cpsClosureRelation_callFresh
    (related : CPSValueRel (.closure body sourceEnv)
      (.closure argName kontName code targetEnv)) :
    ∃ supply capturedVars,
      argName = supply + 1 ∧ kontName = supply + 2 ∧
      CPSNamesBelow targetEnv supply ∧ varsBelow capturedVars supply ∧
      argName ∉ capturedVars ∧ kontName ∉ capturedVars ∧
      argName ≠ kontName := by
  cases related with
  | closure body sourceEnv targetEnv argName kontName supply vars
      argNameEq kontNameEq envNamesBelow namesBelow captured =>
      have argFresh : argName ∉ vars := by
        intro member
        have below := namesBelow argName member
        omega
      have kontFresh : kontName ∉ vars := by
        intro member
        have below := namesBelow kontName member
        omega
      refine ⟨supply, vars, argNameEq, kontNameEq, envNamesBelow,
        namesBelow, argFresh, kontFresh, ?_⟩
      omega

theorem cpsRecClosureRelation_callFresh
    (related : CPSValueRel (.recClosure body sourceEnv)
      (.recClosure fnName argName kontName code targetEnv)) :
    ∃ supply capturedVars,
      fnName = supply ∧ argName = supply + 1 ∧ kontName = supply + 2 ∧
      CPSNamesBelow targetEnv supply ∧ varsBelow capturedVars supply ∧
      fnName ∉ capturedVars ∧ argName ∉ capturedVars ∧
      kontName ∉ capturedVars ∧
      fnName ≠ argName ∧ fnName ≠ kontName ∧ argName ≠ kontName := by
  cases related with
  | recClosure body sourceEnv targetEnv fnName argName kontName supply
      vars fnNameEq argNameEq kontNameEq envNamesBelow namesBelow captured =>
      have fnFresh : fnName ∉ vars := by
        intro member
        have below := namesBelow fnName member
        omega
      have argFresh : argName ∉ vars := by
        intro member
        have below := namesBelow argName member
        omega
      have kontFresh : kontName ∉ vars := by
        intro member
        have below := namesBelow kontName member
        omega
      refine ⟨supply, vars, fnNameEq, argNameEq, kontNameEq,
        envNamesBelow, namesBelow, fnFresh, argFresh, kontFresh,
        ?_, ?_, ?_⟩ <;> omega

theorem fEnvCPSRel_closureCall_ofValueRel
    (targetFunction : CPSValue)
    (functionRelated : CPSValueRel (.closure body sourceEnv) targetFunction)
    (argumentRelated : CPSValueRel argument targetArgument)
    (targetKont : CPSValue) :
    ∃ argName kontName functionBody capturedTarget closureSupply capturedVars,
      targetFunction =
          .closure argName kontName functionBody capturedTarget ∧
      argName = closureSupply + 1 ∧ kontName = closureSupply + 2 ∧
      CPSNamesBelow capturedTarget closureSupply ∧
      varsBelow capturedVars closureSupply ∧
      FEnvCPSRel (.cons argument sourceEnv)
        (.bind argName targetArgument
          (.bind kontName targetKont capturedTarget))
        (argName :: capturedVars) ∧
      CPSNamesBelow
        (.bind argName targetArgument
          (.bind kontName targetKont capturedTarget))
        (closureSupply + 3) ∧
      varsBelow (argName :: capturedVars) (closureSupply + 3) := by
  cases functionRelated with
  | closure body sourceEnv capturedTarget argName kontName closureSupply
      capturedVars argNameEq kontNameEq capturedNames capturedVarsBelow
      capturedRelated =>
      have argFresh : argName ∉ capturedVars := by
        intro member
        have below := capturedVarsBelow argName member
        omega
      have kontFresh : kontName ∉ capturedVars := by
        intro member
        have below := capturedVarsBelow kontName member
        omega
      have callRelated :
          FEnvCPSRel (.cons argument sourceEnv)
            (.bind argName targetArgument
              (.bind kontName targetKont capturedTarget))
            (argName :: capturedVars) :=
        .cons argument sourceEnv
          (.bind kontName targetKont capturedTarget) targetArgument argName
          capturedVars argFresh argumentRelated
          (.skip sourceEnv capturedTarget kontName targetKont capturedVars
            kontFresh capturedRelated)
      have callNames :
          CPSNamesBelow
            (.bind argName targetArgument
              (.bind kontName targetKont capturedTarget))
            (closureSupply + 3) := by
        exact .bind argName targetArgument
          (.bind kontName targetKont capturedTarget) (closureSupply + 3)
          (by omega)
          (.bind kontName targetKont capturedTarget (closureSupply + 3)
            (by omega)
            (cpsNamesBelow_mono capturedNames (by omega)))
      have callVars : varsBelow (argName :: capturedVars) (closureSupply + 3) := by
        intro name member
        simp only [List.mem_cons] at member
        rcases member with equal | member
        · subst name
          omega
        · exact Nat.lt_trans (capturedVarsBelow name member) (by omega)
      exact ⟨argName, kontName,
        cpsCompile body (argName :: capturedVars) (closureSupply + 3)
          (fun value _ => .jump (.var kontName) value),
        capturedTarget, closureSupply, capturedVars, rfl, argNameEq,
        kontNameEq, capturedNames, capturedVarsBelow, callRelated, callNames,
        callVars⟩

theorem fEnvCPSRel_recClosureCall_ofValueRel
    (targetFunction : CPSValue)
    (functionRelated :
      CPSValueRel (.recClosure body sourceEnv) targetFunction)
    (argumentRelated : CPSValueRel argument targetArgument)
    (targetKont : CPSValue) :
    ∃ fnName argName kontName functionBody capturedTarget closureSupply
        capturedVars,
      targetFunction =
          .recClosure fnName argName kontName functionBody capturedTarget ∧
      fnName = closureSupply ∧ argName = closureSupply + 1 ∧
      kontName = closureSupply + 2 ∧
      CPSNamesBelow capturedTarget closureSupply ∧
      varsBelow capturedVars closureSupply ∧
      FEnvCPSRel
        (.cons argument (.cons (.recClosure body sourceEnv) sourceEnv))
        (.bind argName targetArgument
          (.bind fnName targetFunction
            (.bind kontName targetKont capturedTarget)))
        (argName :: fnName :: capturedVars) ∧
      CPSNamesBelow
        (.bind argName targetArgument
          (.bind fnName targetFunction
            (.bind kontName targetKont capturedTarget)))
        (closureSupply + 3) ∧
      varsBelow (argName :: fnName :: capturedVars) (closureSupply + 3) := by
  cases functionRelated with
  | recClosure body sourceEnv capturedTarget fnName argName kontName
      closureSupply capturedVars fnNameEq argNameEq kontNameEq capturedNames
      capturedVarsBelow capturedRelated =>
      have fnFresh : fnName ∉ capturedVars := by
        intro member
        have below := capturedVarsBelow fnName member
        omega
      have kontFresh : kontName ∉ capturedVars := by
        intro member
        have below := capturedVarsBelow kontName member
        omega
      have argFresh : argName ∉ fnName :: capturedVars := by
        intro member
        simp only [List.mem_cons] at member
        rcases member with equal | member
        · subst argName
          omega
        · have below := capturedVarsBelow argName member
          omega
      have selfRelated :
          CPSValueRel (.recClosure body sourceEnv)
            (.recClosure fnName argName kontName
              (cpsCompile body (argName :: fnName :: capturedVars)
                (closureSupply + 3)
                (fun value _ => .jump (.var kontName) value))
              capturedTarget) :=
        .recClosure body sourceEnv capturedTarget fnName argName kontName
          closureSupply capturedVars fnNameEq argNameEq kontNameEq
          capturedNames capturedVarsBelow capturedRelated
      let recursiveTargetValue :=
        CPSValue.recClosure fnName argName kontName
          (cpsCompile body (argName :: fnName :: capturedVars)
            (closureSupply + 3)
            (fun value _ => .jump (.var kontName) value))
          capturedTarget
      have recursiveRelated :
          FEnvCPSRel
            (.cons argument (.cons (.recClosure body sourceEnv) sourceEnv))
            (.bind argName targetArgument
              (.bind fnName
                (.recClosure fnName argName kontName
                  (cpsCompile body (argName :: fnName :: capturedVars)
                    (closureSupply + 3)
                    (fun value _ => .jump (.var kontName) value))
                  capturedTarget)
                (.bind kontName targetKont capturedTarget)))
            (argName :: fnName :: capturedVars) := by
        have capturedWithKont :
            FEnvCPSRel sourceEnv
              (.bind kontName targetKont capturedTarget) capturedVars :=
          .skip sourceEnv capturedTarget kontName targetKont capturedVars
            kontFresh capturedRelated
        have recursiveWithKont :
            FEnvCPSRel
              (.cons (.recClosure body sourceEnv) sourceEnv)
              (.bind fnName
                (.recClosure fnName argName kontName
                  (cpsCompile body (argName :: fnName :: capturedVars)
                    (closureSupply + 3)
                    (fun value _ => .jump (.var kontName) value))
                  capturedTarget)
                (.bind kontName targetKont capturedTarget))
              (fnName :: capturedVars) :=
          .cons (.recClosure body sourceEnv) sourceEnv
            (.bind kontName targetKont capturedTarget)
            (.recClosure fnName argName kontName
              (cpsCompile body (argName :: fnName :: capturedVars)
                (closureSupply + 3)
                (fun value _ => .jump (.var kontName) value))
              capturedTarget)
            fnName capturedVars fnFresh selfRelated capturedWithKont
        exact .cons argument
          (.cons (.recClosure body sourceEnv) sourceEnv)
          (.bind fnName
            (.recClosure fnName argName kontName
              (cpsCompile body (argName :: fnName :: capturedVars)
                (closureSupply + 3)
                (fun value _ => .jump (.var kontName) value))
              capturedTarget)
            (.bind kontName targetKont capturedTarget))
          targetArgument argName (fnName :: capturedVars) argFresh
          argumentRelated recursiveWithKont
      have callNames :
          CPSNamesBelow
            (.bind argName targetArgument
              (.bind fnName recursiveTargetValue
                (.bind kontName targetKont capturedTarget)))
              (closureSupply + 3) := by
        exact CPSNamesBelow.bind argName targetArgument
          (.bind fnName recursiveTargetValue
              (.bind kontName targetKont capturedTarget))
          (closureSupply + 3) (by omega)
          (CPSNamesBelow.bind fnName recursiveTargetValue
              (.bind kontName targetKont capturedTarget)
              (closureSupply + 3) (by omega)
              (CPSNamesBelow.bind kontName targetKont capturedTarget
                (closureSupply + 3) (by omega)
                (cpsNamesBelow_mono capturedNames (by omega))))
      have callVars :
          varsBelow (argName :: fnName :: capturedVars)
            (closureSupply + 3) := by
        intro name member
        simp only [List.mem_cons] at member
        rcases member with equal | member
        · subst name
          omega
        · rcases member with equal | member
          · subst name
            omega
          · exact Nat.lt_trans (capturedVarsBelow name member) (by omega)
      exact ⟨fnName, argName, kontName,
        cpsCompile body (argName :: fnName :: capturedVars)
          (closureSupply + 3) (fun value _ => .jump (.var kontName) value),
        capturedTarget, closureSupply, capturedVars, rfl, fnNameEq, argNameEq,
        kontNameEq, capturedNames, capturedVarsBelow, recursiveRelated,
        callNames, callVars⟩

theorem fEnvCPSRel_dropHead
    (value : FValue) (sourceEnv : FEnv) (targetEnv : CPSEnv)
    (name : Nat) (vars : List Nat)
    (related : FEnvCPSRel (.cons value sourceEnv) targetEnv (name :: vars))
    (fresh : name ∉ vars) :
    FEnvCPSRel sourceEnv targetEnv vars := by
  cases related with
  | cons value' sourceEnv' targetEnv' targetValue name' vars' fresh'
      valueRel restRel =>
      exact .skip sourceEnv targetEnv' name targetValue vars fresh restRel
  | skip sourceEnv' targetEnv' targetName targetValue vars' fresh' restRel =>
      exact .skip sourceEnv targetEnv' targetName targetValue vars
        (by
          intro member
          apply fresh'
          exact List.mem_cons_of_mem name member)
        (fEnvCPSRel_dropHead value sourceEnv targetEnv' name vars restRel
          fresh)
termination_by targetEnv
decreasing_by simp_wf; simp_all; omega

theorem cps_lambda_compiles_to_related_closure (body : FExpr) :
    CPSValueRel (.closure body FEnv.nil)
      (.closure 1 2
        (cpsCompile body [1] 3
          (fun value _ => .jump (.var 2) value))
        CPSEnv.nil) := by
  exact .closure body FEnv.nil CPSEnv.nil 1 2 0 []
    rfl rfl (.nil 0) (by intro name member; simp at member)
    (.nil CPSEnv.nil)

theorem cps_lambda_evaluates_to_related_closure (body : FExpr) :
    evalCPS 3 CPSEnv.nil (cpsTransform (.lam body)) =
      some (.closure 1 2
        (cpsCompile body [1] 3
          (fun value _ => .jump (.var 2) value))
        CPSEnv.nil) := by
  rfl

inductive CPSBigEval : CPSEnv → CPSExpr → CPSValue → Prop where
  | jumpHalt (env : CPSEnv) (kont value : CPSAtom) (result : CPSValue)
        (halted : cpsAtomValue env kont = some .halt)
        (evaluated : cpsAtomValue env value = some result) :
        CPSBigEval env (.jump kont value) result
  | jumpContinuation (env : CPSEnv) (kont value : CPSAtom)
        (parameter : Nat) (body : CPSExpr) (captured : CPSEnv)
        (result argument : CPSValue)
        (continuation :
          cpsAtomValue env kont = some (.continuation parameter body captured))
        (evaluated : cpsAtomValue env value = some argument)
        (bodyEval : CPSBigEval (.bind parameter argument captured) body result) :
        CPSBigEval env (.jump kont value) result
  | letVal (env : CPSEnv) (name : Nat) (atom : CPSAtom)
        (body : CPSExpr) (value result : CPSValue)
        (evaluated : cpsAtomValue env atom = some value)
        (bodyEval : CPSBigEval (.bind name value env) body result) :
        CPSBigEval env (.letVal name atom body) result
  | letAdd (env : CPSEnv) (name : Nat) (left right : CPSAtom)
        (body : CPSExpr) (leftValue rightValue : Nat) (result : CPSValue)
        (leftEval : cpsAtomValue env left = some (.nat leftValue))
        (rightEval : cpsAtomValue env right = some (.nat rightValue))
        (bodyEval :
          CPSBigEval (.bind name (.nat (leftValue + rightValue)) env)
            body result) :
        CPSBigEval env (.letAdd name left right body) result
  | branchZero (env : CPSEnv) (test : CPSAtom) (yes no : CPSExpr)
        (result : CPSValue)
        (testEval : cpsAtomValue env test = some (.nat 0))
        (branchEval : CPSBigEval env yes result) :
        CPSBigEval env (.branchZero test yes no) result
  | branchNonzero (env : CPSEnv) (test : CPSAtom) (yes no : CPSExpr)
        (value : Nat) (result : CPSValue)
        (testEval : cpsAtomValue env test = some (.nat (value + 1)))
        (branchEval : CPSBigEval env no result) :
        CPSBigEval env (.branchZero test yes no) result
  | letFun (env : CPSEnv) (name argument kont : Nat)
        (functionBody next : CPSExpr) (result : CPSValue)
        (nextEval :
          CPSBigEval
            (.bind name (.closure argument kont functionBody env) env)
            next result) :
        CPSBigEval env (.letFun name argument kont functionBody next) result
  | letRecFun (env : CPSEnv) (name argument kont : Nat)
        (functionBody next : CPSExpr) (result : CPSValue)
        (nextEval :
          CPSBigEval
            (.bind name (.recClosure name argument kont functionBody env) env)
            next result) :
        CPSBigEval env (.letRecFun name argument kont functionBody next) result
  | applyClosure (env : CPSEnv) (fn argument kont : CPSAtom)
        (argName kontName : Nat) (body : CPSExpr) (captured : CPSEnv)
        (argValue kontValue result : CPSValue)
        (fnEval : cpsAtomValue env fn =
          some (.closure argName kontName body captured))
        (argEval : cpsAtomValue env argument = some argValue)
        (kontEval : cpsAtomValue env kont = some kontValue)
        (bodyEval :
          CPSBigEval (.bind argName argValue (.bind kontName kontValue captured))
            body result) :
        CPSBigEval env (.apply fn argument kont) result
  | applyRecClosure (env : CPSEnv) (fn argument kont : CPSAtom)
        (fnName argName kontName : Nat) (body : CPSExpr) (captured : CPSEnv)
        (argValue kontValue result : CPSValue)
        (fnEval : cpsAtomValue env fn =
          some (.recClosure fnName argName kontName body captured))
        (argEval : cpsAtomValue env argument = some argValue)
        (kontEval : cpsAtomValue env kont = some kontValue)
        (bodyEval :
          CPSBigEval
            (.bind argName argValue
              (.bind fnName (.recClosure fnName argName kontName body captured)
                (.bind kontName kontValue captured)))
            body result) :
        CPSBigEval env (.apply fn argument kont) result
  | letCont (env : CPSEnv) (name parameter : Nat)
        (continuation next : CPSExpr) (result : CPSValue)
        (nextEval :
          CPSBigEval
            (.bind name (.continuation parameter continuation env) env)
            next result) :
        CPSBigEval env (.letCont name parameter continuation next) result

theorem cpsCompile_int_preserves (env : CPSEnv) (vars : List Nat)
    (supply value : Nat) :
    CPSBigEval env
      (cpsCompile (.int value) vars supply
        (fun atom _ => .jump .halt atom))
      (.nat value) := by
  change CPSBigEval env (.jump .halt (.int value)) (.nat value)
  exact .jumpHalt env .halt (.int value) (.nat value) rfl rfl

theorem cpsCompile_var_preserves
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (found : fLookup sourceEnv index = some sourceValue)
    (supply : Nat) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile (.var index) vars supply
          (fun atom _ => .jump .halt atom))
        targetValue ∧
      CPSValueRel sourceValue targetValue := by
  obtain ⟨targetValue, atomValue, valueRel⟩ :=
    fEnvCPSRel_var related found
  refine ⟨targetValue, ?_, valueRel⟩
  obtain ⟨name, indexed⟩ := fEnvCPSRel_index related found
  simp only [cpsCompile, indexed]
  simpa [List.getD, indexed] using
    (show CPSBigEval targetEnv
      (.jump .halt (.var (vars.getD index 0))) targetValue from by
      exact .jumpHalt targetEnv .halt (.var (vars.getD index 0))
        targetValue rfl atomValue)

def CPSAtomContextHolds (env : CPSEnv)
    (context : List (CPSAtom × CPSValue)) : Prop :=
  ∀ atom value, (atom, value) ∈ context →
    cpsAtomValue env atom = some value

def CPSContinuationCorrect (sourceEnv : FEnv)
    (vars : List Nat)
    (context : List (CPSAtom × CPSValue))
    (continuation : CPSAtom → Nat → CPSExpr)
    (inputValue outputValue : FValue) : Prop :=
  ∀ (env : CPSEnv)
      (supply : Nat) (atom : CPSAtom)
      (targetValue : CPSValue),
    FEnvCPSRel sourceEnv env vars →
    CPSNamesBelow env supply →
    varsBelow vars supply →
    CPSAtomContextHolds env context →
    cpsAtomValue env atom = some targetValue →
    CPSValueRel inputValue targetValue →
    ∃ result, CPSBigEval env (continuation atom supply) result ∧
      CPSValueRel outputValue result

theorem cpsContinuationCorrect_guard
    (correct : CPSContinuationCorrect sourceEnv vars context continuation
      (.nat value) outputValue) :
    CPSContinuationCorrect sourceEnv vars context
      (fun atom supply => cpsGuard atom (continuation atom supply)) (.nat value) outputValue := by
  intro env supply atom targetValue related names variables holds atomEval valueRel
  cases valueRel
  obtain ⟨result, evaluation, relation⟩ :=
    correct env supply atom (.nat value) related names variables holds atomEval (.nat value)
  refine ⟨result, ?_, relation⟩
  cases value with
  | zero => exact .branchZero _ _ _ _ _ atomEval evaluation
  | succ value => exact .branchNonzero _ _ _ _ _ _ atomEval evaluation

theorem cpsContinuationCorrect_lift
    (sourceEnv : FEnv) (vars : List Nat)
    (context : List (CPSAtom × CPSValue))
    (continuation : CPSAtom → Nat → CPSExpr)
    (inputValue outputValue boundValue : FValue) (newName : Nat)
    (fresh : newName ∉ vars)
    (correct :
      CPSContinuationCorrect sourceEnv vars context continuation
        inputValue outputValue) :
    CPSContinuationCorrect (.cons boundValue sourceEnv) (newName :: vars)
      context continuation inputValue outputValue := by
  intro env supply atom targetValue related envNamesBelow namesBelow
    contextHolds atomEval valueRel
  exact correct env supply atom targetValue
    (fEnvCPSRel_dropHead boundValue sourceEnv env newName vars related fresh)
    envNamesBelow
    (by
      intro name member
      exact namesBelow name (List.mem_cons_of_mem newName member))
    contextHolds atomEval valueRel

theorem cpsNamesBelow_bind
    (namesBelow : CPSNamesBelow env supply)
    (fresh : supply < nextSupply) (value : CPSValue) :
    CPSNamesBelow (.bind supply value env) nextSupply := by
  exact .bind supply value env nextSupply fresh
    (cpsNamesBelow_mono namesBelow (Nat.le_of_lt fresh))

theorem cpsLookup_nameBelow
    (namesBelow : CPSNamesBelow env supply)
    (found : cpsLookup env name = some value) :
    name < supply := by
  induction namesBelow with
  | nil supply => simp [cpsLookup] at found
  | bind bound stored rest supply boundBelow restBelow ih =>
      simp only [cpsLookup] at found
      split at found
      · rename_i equal
        have : name = bound := equal.symm
        subst name
        exact boundBelow
      · exact ih found

theorem cpsLookup_bind_neq (name newName : Nat) (value : CPSValue)
    (env : CPSEnv) (different : name ≠ newName) :
    cpsLookup (.bind newName value env) name = cpsLookup env name := by
  simp [cpsLookup, different.symm]

theorem cpsAtomValue_bind_neq (env : CPSEnv) (newName : Nat)
    (value : CPSValue) (atom : CPSAtom)
    (different : ∀ name, atom = .var name → name ≠ newName) :
    cpsAtomValue (.bind newName value env) atom = cpsAtomValue env atom := by
  cases atom with
  | var name =>
      change cpsLookup (.bind newName value env) name =
        cpsLookup env name
      exact cpsLookup_bind_neq name newName value env (different name rfl)
  | int number => rfl
  | halt => rfl

theorem cpsAtomContextHolds_bind (env : CPSEnv)
    (context : List (CPSAtom × CPSValue)) (supply : Nat)
    (newValue : CPSValue) (namesBelow : CPSNamesBelow env supply)
    (holds : CPSAtomContextHolds env context) :
    CPSAtomContextHolds (.bind supply newValue env) context := by
  intro atom value member
  have atomValue := holds atom value member
  have stable :
      cpsAtomValue (.bind supply newValue env) atom = cpsAtomValue env atom := by
    apply cpsAtomValue_bind_neq
    intro name atomEq
    subst atom
    have nameBelow := cpsLookup_nameBelow namesBelow atomValue
    omega
  rw [stable]
  exact atomValue

theorem cpsContinuationCorrect_letVal
    (sourceEnv : FEnv) (vars : List Nat)
    (context : List (CPSAtom × CPSValue))
    (continuation : CPSAtom → Nat → CPSExpr)
    (sourceValue outputValue : FValue)
    (correct :
      CPSContinuationCorrect sourceEnv vars context continuation sourceValue
        outputValue) :
    CPSContinuationCorrect sourceEnv vars context
      (fun atom supply =>
        .letVal supply atom (continuation (.var supply) (supply + 1)))
      sourceValue outputValue := by
  intro env supply atom targetValue related envNamesBelow
    namesBelow contextHolds atomEval valueRel
  have extendedRelated :
      FEnvCPSRel sourceEnv (.bind supply targetValue env) vars :=
    .skip sourceEnv env supply targetValue vars
      (by
        intro member
        have below := namesBelow supply member
        omega)
      related
  have extendedNames :
      CPSNamesBelow (.bind supply targetValue env) (supply + 1) := by
    apply cpsNamesBelow_bind envNamesBelow
    omega
  obtain ⟨result, resultEval, resultRel⟩ :=
    correct (.bind supply targetValue env) (supply + 1) (.var supply)
      targetValue extendedRelated
      extendedNames (varsBelow_mono namesBelow (by omega))
      (cpsAtomContextHolds_bind env context supply targetValue
        envNamesBelow contextHolds)
      (by simp [cpsAtomValue, cpsLookup]) valueRel
  refine ⟨result, ?_, resultRel⟩
  exact .letVal env supply atom
    (continuation (.var supply) (supply + 1)) targetValue result
    atomEval resultEval

theorem cpsContinuationCorrect_letAdd
    (sourceEnv : FEnv) (vars : List Nat)
    (context : List (CPSAtom × CPSValue))
    (leftAtom : CPSAtom) (leftValue rightValue : Nat)
    (continuation : CPSAtom → Nat → CPSExpr)
    (outputValue : FValue)
    (correct :
      CPSContinuationCorrect sourceEnv vars context continuation
        (.nat (leftValue + rightValue)) outputValue) :
    CPSContinuationCorrect sourceEnv
      vars
      ((leftAtom, .nat leftValue) :: context)
      (fun atom supply =>
        .letAdd supply leftAtom atom
          (continuation (.var supply) (supply + 1)))
      (.nat rightValue) outputValue := by
  intro env supply atom targetValue related envNamesBelow
    namesBelow contextHolds atomEval valueRel
  cases valueRel
  have leftEval := contextHolds leftAtom (.nat leftValue) (by simp)
  have baseContextHolds : CPSAtomContextHolds env context := by
    intro contextAtom contextValue member
    exact contextHolds contextAtom contextValue (by simp [member])
  have extendedRelated :
      FEnvCPSRel sourceEnv
        (.bind supply (.nat (leftValue + rightValue)) env) vars :=
    .skip sourceEnv env supply (.nat (leftValue + rightValue)) vars
      (by
        intro member
        have below := namesBelow supply member
        omega)
      related
  have extendedNames :
      CPSNamesBelow
        (.bind supply (.nat (leftValue + rightValue)) env) (supply + 1) := by
    apply cpsNamesBelow_bind envNamesBelow
    omega
  obtain ⟨result, resultEval, resultRel⟩ :=
    correct
      (.bind supply (.nat (leftValue + rightValue)) env)
      (supply + 1) (.var supply)
      (.nat (leftValue + rightValue)) extendedRelated extendedNames
      (varsBelow_mono namesBelow (by omega))
      (cpsAtomContextHolds_bind env
        context supply (.nat (leftValue + rightValue)) envNamesBelow
        baseContextHolds)
      (by simp [cpsAtomValue, cpsLookup])
      (.nat (leftValue + rightValue))
  refine ⟨result, ?_, resultRel⟩
  exact .letAdd env supply leftAtom atom
    (continuation (.var supply) (supply + 1))
    leftValue rightValue result leftEval (by simpa using atomEval) resultEval

theorem cpsCompile_int_continuation_preserves
    {sourceEnv : FEnv} {env : CPSEnv} {vars : List Nat}
    (related : FEnvCPSRel sourceEnv env vars)
    (context : List (CPSAtom × CPSValue))
    (continuation : CPSAtom → Nat → CPSExpr)
    (continuationCorrect :
      CPSContinuationCorrect sourceEnv vars context continuation
        (.nat value) outputValue)
    (supply : Nat)
    (envNamesBelow : CPSNamesBelow env supply)
    (namesBelow : varsBelow vars supply)
    (contextHolds : CPSAtomContextHolds env context) :
    ∃ targetValue,
      CPSBigEval env
        (cpsCompile (.int value) vars supply continuation) targetValue ∧
      CPSValueRel outputValue targetValue := by
  obtain ⟨result, evaluation, related⟩ :=
    continuationCorrect env supply (.int value) (.nat value) related
      envNamesBelow namesBelow contextHolds rfl (.nat value)
  exact ⟨result, by simpa [cpsCompile] using evaluation, related⟩

theorem cpsCompile_var_continuation_preserves
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (found : fLookup sourceEnv index = some sourceValue)
    (context : List (CPSAtom × CPSValue))
    (continuation : CPSAtom → Nat → CPSExpr)
    (continuationCorrect :
      CPSContinuationCorrect sourceEnv vars context continuation
        sourceValue outputValue)
    (supply : Nat) (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply)
    (contextHolds : CPSAtomContextHolds targetEnv context) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile (.var index) vars supply continuation) targetValue ∧
      CPSValueRel outputValue targetValue := by
  obtain ⟨atomValue, atomEval, valueRel⟩ :=
    fEnvCPSRel_var related found
  obtain ⟨result, evaluation, resultRel⟩ :=
    continuationCorrect targetEnv supply (.var (vars.getD index 0)) atomValue related
      envNamesBelow namesBelow contextHolds
      atomEval valueRel
  obtain ⟨name, indexed⟩ := fEnvCPSRel_index related found
  exact ⟨result, by simpa [cpsCompile, List.getD, indexed] using evaluation, resultRel⟩

theorem cpsCompile_lambda_continuation_preserves
    (captured : FEnvCPSRel sourceEnv targetEnv vars)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply)
    (context : List (CPSAtom × CPSValue))
    (contextHolds : CPSAtomContextHolds targetEnv context)
    (continuation : CPSAtom → Nat → CPSExpr)
    (continuationCorrect :
      CPSContinuationCorrect sourceEnv vars context continuation
        (.closure body sourceEnv) outputValue) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile (.lam body) vars supply continuation) targetValue ∧
      CPSValueRel outputValue targetValue := by
  let functionBody :=
    cpsCompile body ((supply + 1) :: vars) (supply + 3)
      (fun value _ => .jump (.var (supply + 2)) value)
  let functionValue :=
    CPSValue.closure (supply + 1) (supply + 2) functionBody targetEnv
  have functionRel :
      CPSValueRel (.closure body sourceEnv) functionValue :=
    cps_lambda_value_rel captured body supply envNamesBelow namesBelow
  have extendedEnvNames :
      CPSNamesBelow (.bind supply functionValue targetEnv) (supply + 3) := by
    apply cpsNamesBelow_bind envNamesBelow
    omega
  have extendedRelation :
      FEnvCPSRel sourceEnv (.bind supply functionValue targetEnv) vars :=
    .skip sourceEnv targetEnv supply functionValue vars
      (by
        intro member
        have supplyBelow := namesBelow supply member
        omega)
      captured
  have continuationRun :=
    continuationCorrect (.bind supply functionValue targetEnv)
      (supply + 3) (.var supply) functionValue
      extendedRelation extendedEnvNames
      (varsBelow_mono namesBelow (show supply ≤ supply + 3 by omega))
      (cpsAtomContextHolds_bind targetEnv context supply functionValue
        envNamesBelow contextHolds)
      (by simp [cpsAtomValue, cpsLookup]) functionRel
  obtain ⟨result, resultEval, resultRel⟩ := continuationRun
  refine ⟨result, ?_, resultRel⟩
  change CPSBigEval targetEnv
    (.letFun supply (supply + 1) (supply + 2) functionBody
      (continuation (.var supply) (supply + 3)))
    result
  exact .letFun targetEnv supply (supply + 1) (supply + 2) functionBody
    (continuation (.var supply) (supply + 3)) result resultEval

inductive CPSValueForm : FExpr → Prop where
  | int (value : Nat) : CPSValueForm (.int value)
  | var (index : Nat) : CPSValueForm (.var index)
  | lam (body : FExpr) : CPSValueForm (.lam body)

inductive CPSNumericForm : FExpr → Prop where
  | int (value : Nat) : CPSNumericForm (.int value)
  | var (index : Nat) : CPSNumericForm (.var index)
  | add (left right : FExpr)
      (leftForm : CPSNumericForm left)
      (rightForm : CPSNumericForm right) :
      CPSNumericForm (.add left right)
  | ifZero (test yes no : FExpr)
      (testForm : CPSNumericForm test)
      (yesForm : CPSNumericForm yes)
      (noForm : CPSNumericForm no) :
      CPSNumericForm (.ifZero test yes no)
  | letE (bound body : FExpr)
      (boundForm : CPSNumericForm bound)
      (bodyForm : CPSNumericForm body) :
      CPSNumericForm (.letE bound body)

theorem cpsCompile_valueForm_preservation
    (form : CPSValueForm expr)
    (evaluation : FEval sourceEnv expr sourceValue)
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply)
    (context : List (CPSAtom × CPSValue))
    (contextHolds : CPSAtomContextHolds targetEnv context)
    (continuation : CPSAtom → Nat → CPSExpr)
    (continuationCorrect :
      CPSContinuationCorrect sourceEnv vars context continuation
        sourceValue outputValue) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile expr vars supply continuation) targetValue ∧
      CPSValueRel outputValue targetValue := by
  cases form with
  | int value =>
      cases evaluation with
      | int sourceEnv value =>
          exact cpsCompile_int_continuation_preserves related context
            continuation continuationCorrect supply envNamesBelow namesBelow
            contextHolds
  | var index =>
      cases evaluation with
      | var sourceEnv index sourceValue found =>
          exact cpsCompile_var_continuation_preserves related found context
            continuation continuationCorrect supply envNamesBelow namesBelow
            contextHolds
  | lam body =>
      cases evaluation with
      | lam sourceEnv body =>
          exact cpsCompile_lambda_continuation_preserves related
            envNamesBelow namesBelow context contextHolds continuation
            continuationCorrect

theorem cpsCompile_numericForm_preservation
    (form : CPSNumericForm expr)
    (evaluation : FEval sourceEnv expr sourceValue)
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply)
    (context : List (CPSAtom × CPSValue))
    (contextHolds : CPSAtomContextHolds targetEnv context)
    (continuation : CPSAtom → Nat → CPSExpr)
    (continuationCorrect :
      CPSContinuationCorrect sourceEnv vars context continuation
        sourceValue outputValue) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile expr vars supply continuation) targetValue ∧
      CPSValueRel outputValue targetValue := by
  induction form generalizing sourceEnv targetEnv vars supply context
      continuation sourceValue outputValue related envNamesBelow namesBelow
      contextHolds continuationCorrect with
  | int value =>
      cases evaluation with
      | int sourceEnv value =>
          exact cpsCompile_valueForm_preservation (.int value)
            (.int sourceEnv value) related envNamesBelow namesBelow context
            contextHolds continuation continuationCorrect
  | var index =>
      cases evaluation with
      | var sourceEnv index value found =>
          exact cpsCompile_var_continuation_preserves related found context
            continuation continuationCorrect supply envNamesBelow namesBelow
            contextHolds
  | ifZero test yes no testForm yesForm noForm ihTest ihYes ihNo =>
      cases evaluation with
      | ifZero sourceEnv test yes no value testEval branchEval =>
          have testContinuationCorrect :
              CPSContinuationCorrect sourceEnv vars context
                (fun testAtom nextSupply =>
                  .branchZero testAtom
                    (cpsCompile yes vars nextSupply continuation)
                    (cpsCompile no vars nextSupply continuation))
                (.nat 0) outputValue := by
            intro env currentSupply testAtom targetTest related'
              envNamesBelow' namesBelow' contextHolds' testAtomEval testRel
            cases testRel with
            | nat =>
                obtain ⟨result, branchEval', resultRel⟩ :=
                  ihYes branchEval related' envNamesBelow' namesBelow'
                    context contextHolds' continuation continuationCorrect
                exact ⟨result,
                  .branchZero env testAtom
                    (cpsCompile yes vars currentSupply continuation)
                    (cpsCompile no vars currentSupply continuation) result
                    (by simpa using testAtomEval) branchEval',
                  resultRel⟩
          obtain ⟨result, evaluation', resultRel⟩ :=
            ihTest testEval related envNamesBelow namesBelow context
              contextHolds
              (fun testAtom nextSupply =>
                .branchZero testAtom
                  (cpsCompile yes vars nextSupply continuation)
                  (cpsCompile no vars nextSupply continuation))
              testContinuationCorrect
          exact ⟨result, by simpa [cpsCompile] using evaluation', resultRel⟩
      | ifNonzero sourceEnv test yes no testValue value testEval nonzero
          branchEval =>
          cases testValue with
          | zero => contradiction
          | succ testValue =>
              have testContinuationCorrect :
                  CPSContinuationCorrect sourceEnv vars context
                    (fun testAtom nextSupply =>
                      .branchZero testAtom
                        (cpsCompile yes vars nextSupply continuation)
                        (cpsCompile no vars nextSupply continuation))
                    (.nat (testValue + 1)) outputValue := by
                intro env currentSupply testAtom targetTest related'
                  envNamesBelow' namesBelow' contextHolds' testAtomEval
                  testRel
                cases testRel with
                | nat =>
                    obtain ⟨result, branchEval', resultRel⟩ :=
                      ihNo branchEval related' envNamesBelow' namesBelow'
                        context contextHolds' continuation continuationCorrect
                    exact ⟨result,
                      .branchNonzero env testAtom
                        (cpsCompile yes vars currentSupply continuation)
                        (cpsCompile no vars currentSupply continuation)
                        testValue result (by simpa using testAtomEval)
                        branchEval',
                      resultRel⟩
              obtain ⟨result, evaluation', resultRel⟩ :=
                ihTest testEval related envNamesBelow namesBelow context
                  contextHolds
                  (fun testAtom nextSupply =>
                    .branchZero testAtom
                      (cpsCompile yes vars nextSupply continuation)
                      (cpsCompile no vars nextSupply continuation))
                  testContinuationCorrect
              exact ⟨result, by simpa [cpsCompile] using evaluation',
                resultRel⟩
  | letE bound body boundForm bodyForm ihBound ihBody =>
      cases evaluation with
      | letE sourceEnv bound body boundValue result boundEval bodyEval =>
          have boundContinuationCorrect :
              CPSContinuationCorrect sourceEnv vars context
                (fun atom nextSupply =>
                  .letVal nextSupply atom
                    (cpsCompile body (nextSupply :: vars)
                      (nextSupply + 1) continuation))
                boundValue outputValue := by
            intro env currentSupply atom targetBound related'
              envNamesBelow' namesBelow' contextHolds' atomEval valueRel
            have fresh : currentSupply ∉ vars := by
              intro member
              have below := namesBelow' currentSupply member
              omega
            have relatedBody :
                FEnvCPSRel (.cons boundValue sourceEnv)
                  (.bind currentSupply targetBound env)
                  (currentSupply :: vars) :=
              .cons boundValue sourceEnv env targetBound currentSupply vars
                fresh valueRel related'
            have namesBody :
                CPSNamesBelow
                  (.bind currentSupply targetBound env) (currentSupply + 1) := by
              apply cpsNamesBelow_bind envNamesBelow'
              omega
            have varsBody := varsBelow_cons vars currentSupply namesBelow'
            have continuationBody :=
              cpsContinuationCorrect_lift sourceEnv vars context continuation
                sourceValue outputValue boundValue currentSupply fresh
                continuationCorrect
            obtain ⟨bodyResult, bodyResultEval, bodyResultRel⟩ :=
              ihBody bodyEval relatedBody namesBody varsBody context
                (cpsAtomContextHolds_bind env context currentSupply targetBound
                  envNamesBelow' contextHolds')
                continuation continuationBody
            exact ⟨bodyResult,
              .letVal env currentSupply atom
                (cpsCompile body (currentSupply :: vars)
                  (currentSupply + 1) continuation)
                targetBound bodyResult (by simpa using atomEval)
                bodyResultEval,
              bodyResultRel⟩
          obtain ⟨targetValue, resultEval, resultRel⟩ :=
            ihBound boundEval related envNamesBelow namesBelow context
              contextHolds
              (fun atom nextSupply =>
                .letVal nextSupply atom
                  (cpsCompile body (nextSupply :: vars)
                    (nextSupply + 1) continuation))
              boundContinuationCorrect
          exact ⟨targetValue, by simpa [cpsCompile] using resultEval,
            resultRel⟩
  | add left right leftForm rightForm ihLeft ihRight =>
      cases evaluation with
      | add sourceEnv left right leftValue rightValue leftEval rightEval =>
          have leftContinuationCorrect :
              CPSContinuationCorrect sourceEnv vars context
                (fun leftAtom nextSupply =>
                  cpsCompile right vars nextSupply
                    (fun rightAtom finalSupply =>
                      .letAdd finalSupply leftAtom rightAtom
                        (continuation (.var finalSupply)
                          (finalSupply + 1))))
                (.nat leftValue) outputValue := by
            intro env currentSupply leftAtom targetLeft related'
              envNamesBelow' namesBelow' contextHolds' leftEval' leftRel
            cases leftRel with
            | nat =>
                have extendedContextHolds :
                    CPSAtomContextHolds env
                      ((leftAtom, .nat leftValue) :: context) := by
                  intro atom contextValue member
                  simp only [List.mem_cons] at member
                  rcases member with equal | member
                  · cases equal
                    exact leftEval'
                  · exact contextHolds' atom contextValue member
                have finalContinuationCorrect :
                    CPSContinuationCorrect sourceEnv vars
                      ((leftAtom, .nat leftValue) :: context)
                      (fun rightAtom finalSupply =>
                        .letAdd finalSupply leftAtom rightAtom
                          (continuation (.var finalSupply)
                            (finalSupply + 1)))
                      (.nat rightValue) outputValue := by
                  simpa [CPSContinuationCorrect] using
                    (cpsContinuationCorrect_letAdd sourceEnv vars context
                      leftAtom leftValue rightValue continuation outputValue
                      continuationCorrect)
                obtain ⟨result, resultEval, resultRel⟩ :=
                  ihRight rightEval related' envNamesBelow' namesBelow'
                    ((leftAtom, .nat leftValue) :: context)
                    extendedContextHolds
                    (fun rightAtom finalSupply =>
                      .letAdd finalSupply leftAtom rightAtom
                        (continuation (.var finalSupply)
                          (finalSupply + 1)))
                    finalContinuationCorrect
                exact ⟨result, by simpa [cpsCompile] using resultEval,
                  resultRel⟩
          obtain ⟨targetValue, resultEval, resultRel⟩ :=
            ihLeft leftEval related envNamesBelow namesBelow context
              contextHolds
              (fun leftAtom nextSupply => cpsGuard leftAtom (
                cpsCompile right vars nextSupply
                  (fun rightAtom finalSupply =>
                    .letAdd finalSupply leftAtom rightAtom
                      (continuation (.var finalSupply)
                        (finalSupply + 1)))))
              (cpsContinuationCorrect_guard leftContinuationCorrect)
          exact ⟨targetValue, by simpa [cpsCompile] using resultEval,
            resultRel⟩

inductive CPSObservableForm : FExpr → Prop where
  | numeric (expr : FExpr) (form : CPSNumericForm expr) :
      CPSObservableForm expr
  | value (expr : FExpr) (form : CPSValueForm expr) :
      CPSObservableForm expr

theorem cpsCompile_observableForm_preservation
    (form : CPSObservableForm expr)
    (evaluation : FEval sourceEnv expr sourceValue)
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply)
    (context : List (CPSAtom × CPSValue))
    (contextHolds : CPSAtomContextHolds targetEnv context)
    (continuation : CPSAtom → Nat → CPSExpr)
    (continuationCorrect :
      CPSContinuationCorrect sourceEnv vars context continuation
        sourceValue outputValue) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile expr vars supply continuation) targetValue ∧
      CPSValueRel outputValue targetValue := by
  cases form with
  | numeric numericForm =>
      exact cpsCompile_numericForm_preservation numericForm evaluation
        related envNamesBelow namesBelow context contextHolds continuation
        continuationCorrect
  | value valueForm =>
      exact cpsCompile_valueForm_preservation valueForm evaluation related
        envNamesBelow namesBelow context contextHolds continuation
        continuationCorrect

inductive CPSApplicationFreeForm : FExpr → Prop where
  | int (value : Nat) : CPSApplicationFreeForm (.int value)
  | var (index : Nat) : CPSApplicationFreeForm (.var index)
  | lam (body : FExpr) : CPSApplicationFreeForm (.lam body)
  | add (left right : FExpr)
      (leftForm : CPSNumericForm left)
      (rightForm : CPSNumericForm right) :
      CPSApplicationFreeForm (.add left right)
  | ifZero (test yes no : FExpr)
      (testForm : CPSNumericForm test)
      (yesForm : CPSApplicationFreeForm yes)
      (noForm : CPSApplicationFreeForm no) :
      CPSApplicationFreeForm (.ifZero test yes no)
  | letE (bound body : FExpr)
      (boundForm : CPSApplicationFreeForm bound)
      (bodyForm : CPSApplicationFreeForm body) :
      CPSApplicationFreeForm (.letE bound body)
  | letRec (fn body : FExpr)
      (bodyForm : CPSApplicationFreeForm body) :
      CPSApplicationFreeForm (.letRec fn body)

theorem cpsCompile_applicationFreeForm_preservation
    (form : CPSApplicationFreeForm expr)
    (evaluation : FEval sourceEnv expr sourceValue)
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply)
    (context : List (CPSAtom × CPSValue))
    (contextHolds : CPSAtomContextHolds targetEnv context)
    (continuation : CPSAtom → Nat → CPSExpr)
    (continuationCorrect :
      CPSContinuationCorrect sourceEnv vars context continuation
        sourceValue outputValue) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile expr vars supply continuation) targetValue ∧
      CPSValueRel outputValue targetValue := by
  induction form generalizing sourceEnv targetEnv vars supply context
      continuation sourceValue outputValue related envNamesBelow namesBelow
      contextHolds continuationCorrect with
  | int value =>
      exact cpsCompile_valueForm_preservation (.int value) evaluation related
        envNamesBelow namesBelow context contextHolds continuation
        continuationCorrect
  | var index =>
      exact cpsCompile_valueForm_preservation (.var index) evaluation related
        envNamesBelow namesBelow context contextHolds continuation
        continuationCorrect
  | lam body =>
      exact cpsCompile_valueForm_preservation (.lam body) evaluation related
        envNamesBelow namesBelow context contextHolds continuation
        continuationCorrect
  | add left right leftForm rightForm =>
      exact cpsCompile_numericForm_preservation
        (.add left right leftForm rightForm) evaluation related
        envNamesBelow namesBelow context contextHolds continuation
        continuationCorrect
  | ifZero test yes no testForm yesForm noForm ihYes ihNo =>
      cases evaluation with
      | ifZero sourceEnv test yes no value testEval branchEval =>
          have branchContinuationCorrect :
              CPSContinuationCorrect sourceEnv vars context
                (fun testAtom nextSupply =>
                  .branchZero testAtom
                    (cpsCompile yes vars nextSupply continuation)
                    (cpsCompile no vars nextSupply continuation))
                (.nat 0) outputValue := by
            intro env currentSupply testAtom targetTest related'
              envNamesBelow' namesBelow' contextHolds' testAtomEval testRel
            cases testRel with
            | nat =>
                obtain ⟨result, branchEval', resultRel⟩ :=
                  ihYes branchEval related' envNamesBelow' namesBelow'
                    context contextHolds' continuation continuationCorrect
                exact ⟨result,
                  .branchZero env testAtom
                    (cpsCompile yes vars currentSupply continuation)
                    (cpsCompile no vars currentSupply continuation) result
                    (by simpa using testAtomEval) branchEval',
                  resultRel⟩
          obtain ⟨result, evaluation', resultRel⟩ :=
            cpsCompile_numericForm_preservation testForm testEval related
              envNamesBelow namesBelow context contextHolds
              (fun testAtom nextSupply =>
                .branchZero testAtom
                  (cpsCompile yes vars nextSupply continuation)
                  (cpsCompile no vars nextSupply continuation))
              branchContinuationCorrect
          exact ⟨result, by simpa [cpsCompile] using evaluation', resultRel⟩
      | ifNonzero sourceEnv test yes no testValue value testEval nonzero
          branchEval =>
          cases testValue with
          | zero => contradiction
          | succ testValue =>
              have branchContinuationCorrect :
                  CPSContinuationCorrect sourceEnv vars context
                    (fun testAtom nextSupply =>
                      .branchZero testAtom
                        (cpsCompile yes vars nextSupply continuation)
                        (cpsCompile no vars nextSupply continuation))
                    (.nat (testValue + 1)) outputValue := by
                intro env currentSupply testAtom targetTest related'
                  envNamesBelow' namesBelow' contextHolds' testAtomEval
                  testRel
                cases testRel with
                | nat =>
                    obtain ⟨result, branchEval', resultRel⟩ :=
                      ihNo branchEval related' envNamesBelow' namesBelow'
                        context contextHolds' continuation continuationCorrect
                    exact ⟨result,
                      .branchNonzero env testAtom
                        (cpsCompile yes vars currentSupply continuation)
                        (cpsCompile no vars currentSupply continuation)
                        testValue result (by simpa using testAtomEval)
                        branchEval',
                      resultRel⟩
              obtain ⟨result, evaluation', resultRel⟩ :=
                cpsCompile_numericForm_preservation testForm testEval related
                  envNamesBelow namesBelow context contextHolds
                  (fun testAtom nextSupply =>
                    .branchZero testAtom
                      (cpsCompile yes vars nextSupply continuation)
                      (cpsCompile no vars nextSupply continuation))
                  branchContinuationCorrect
              exact ⟨result, by simpa [cpsCompile] using evaluation',
                resultRel⟩
  | letE bound body boundForm bodyForm ihBound ihBody =>
      cases evaluation with
      | letE sourceEnv bound body boundValue result boundEval bodyEval =>
          have boundContinuationCorrect :
              CPSContinuationCorrect sourceEnv vars context
                (fun atom nextSupply =>
                  .letVal nextSupply atom
                    (cpsCompile body (nextSupply :: vars)
                      (nextSupply + 1) continuation))
                boundValue outputValue := by
            intro env currentSupply atom targetBound related'
              envNamesBelow' namesBelow' contextHolds' atomEval valueRel
            have fresh : currentSupply ∉ vars := by
              intro member
              have below := namesBelow' currentSupply member
              omega
            have relatedBody :
                FEnvCPSRel (.cons boundValue sourceEnv)
                  (.bind currentSupply targetBound env)
                  (currentSupply :: vars) :=
              .cons boundValue sourceEnv env targetBound currentSupply vars
                fresh valueRel related'
            have namesBody :
                CPSNamesBelow
                  (.bind currentSupply targetBound env) (currentSupply + 1) := by
              apply cpsNamesBelow_bind envNamesBelow'
              omega
            have varsBody := varsBelow_cons vars currentSupply namesBelow'
            have continuationBody :=
              cpsContinuationCorrect_lift sourceEnv vars context continuation
                sourceValue outputValue boundValue currentSupply fresh
                continuationCorrect
            obtain ⟨bodyResult, bodyResultEval, bodyResultRel⟩ :=
              ihBody bodyEval relatedBody namesBody varsBody context
                (cpsAtomContextHolds_bind env context currentSupply targetBound
                  envNamesBelow' contextHolds')
                continuation continuationBody
            exact ⟨bodyResult,
              .letVal env currentSupply atom
                (cpsCompile body (currentSupply :: vars)
                  (currentSupply + 1) continuation)
                targetBound bodyResult (by simpa using atomEval)
                bodyResultEval,
              bodyResultRel⟩
          obtain ⟨targetValue, resultEval, resultRel⟩ :=
            ihBound boundEval related envNamesBelow namesBelow context
              contextHolds
              (fun atom nextSupply =>
                .letVal nextSupply atom
                  (cpsCompile body (nextSupply :: vars)
                    (nextSupply + 1) continuation))
              boundContinuationCorrect
          exact ⟨targetValue, by simpa [cpsCompile] using resultEval,
            resultRel⟩
  | letRec fn body bodyForm ihBody =>
      cases evaluation with
      | letRec sourceEnv fn body result bodyEval =>
          let recursiveSourceValue := FValue.recClosure fn sourceEnv
          let recursiveTargetValue :=
            CPSValue.recClosure supply (supply + 1) (supply + 2)
              (cpsCompile fn ((supply + 1) :: supply :: vars)
                (supply + 3)
                (fun value _ => .jump (.var (supply + 2)) value))
              targetEnv
          have fresh : supply ∉ vars := by
            intro member
            have below := namesBelow supply member
            omega
          have recursiveValueRel :
              CPSValueRel recursiveSourceValue recursiveTargetValue := by
            exact cps_recClosure_value_rel related fn supply envNamesBelow
              namesBelow
          have relatedBody :
              FEnvCPSRel (.cons recursiveSourceValue sourceEnv)
                (.bind supply recursiveTargetValue targetEnv)
                (supply :: vars) :=
            .cons recursiveSourceValue sourceEnv targetEnv
              recursiveTargetValue supply vars fresh recursiveValueRel related
          have namesBody :
              CPSNamesBelow
                (.bind supply recursiveTargetValue targetEnv)
                (supply + 3) := by
            apply cpsNamesBelow_bind
            · exact cpsNamesBelow_mono envNamesBelow (by omega)
            · omega
          have varsBody : varsBelow (supply :: vars) (supply + 3) := by
            intro name member
            simp only [List.mem_cons] at member
            rcases member with rfl | member
            · omega
            · exact Nat.lt_trans (namesBelow name member) (by omega)
          have continuationBody :=
            cpsContinuationCorrect_lift sourceEnv vars context continuation
              sourceValue outputValue recursiveSourceValue supply fresh
              continuationCorrect
          obtain ⟨bodyResult, bodyResultEval, bodyResultRel⟩ :=
            ihBody bodyEval relatedBody namesBody varsBody context
              (cpsAtomContextHolds_bind targetEnv context supply
                recursiveTargetValue envNamesBelow contextHolds)
              continuation continuationBody
          have compiledEval :
              CPSBigEval targetEnv
                (.letRecFun supply (supply + 1) (supply + 2)
                  (cpsCompile fn ((supply + 1) :: supply :: vars)
                    (supply + 3)
                    (fun value _ => .jump (.var (supply + 2)) value))
                  (cpsCompile body (supply :: vars) (supply + 3)
                    continuation))
                bodyResult := by
            exact .letRecFun targetEnv supply (supply + 1) (supply + 2)
              (cpsCompile fn ((supply + 1) :: supply :: vars)
                (supply + 3)
                (fun value _ => .jump (.var (supply + 2)) value))
              (cpsCompile body (supply :: vars) (supply + 3)
                continuation)
              bodyResult bodyResultEval
          exact ⟨bodyResult, by simpa [cpsCompile] using compiledEval,
            bodyResultRel⟩

theorem cpsCompile_eval_preservation
    (evaluation : FEval sourceEnv expr sourceValue)
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply)
    (context : List (CPSAtom × CPSValue))
    (contextHolds : CPSAtomContextHolds targetEnv context)
    (continuation : CPSAtom → Nat → CPSExpr)
    (continuationCorrect :
      CPSContinuationCorrect sourceEnv vars context continuation
        sourceValue outputValue) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile expr vars supply continuation) targetValue ∧
      CPSValueRel outputValue targetValue := by
  induction evaluation generalizing targetEnv vars supply context
      continuation outputValue envNamesBelow namesBelow contextHolds with
  | int sourceEnv value =>
      exact cpsCompile_valueForm_preservation (.int value)
        (.int sourceEnv value) related envNamesBelow namesBelow context
        contextHolds continuation continuationCorrect
  | var sourceEnv index value found =>
      exact cpsCompile_valueForm_preservation (.var index)
        (.var sourceEnv index value found) related envNamesBelow namesBelow
        context contextHolds continuation continuationCorrect
  | lam sourceEnv body =>
      exact cpsCompile_valueForm_preservation (.lam body)
        (.lam sourceEnv body) related envNamesBelow namesBelow context
        contextHolds continuation continuationCorrect
  | add sourceEnv left right leftValue rightValue leftEval rightEval ihLeft
      ihRight =>
      have leftContinuationCorrect :
          CPSContinuationCorrect sourceEnv vars context
            (fun leftAtom nextSupply =>
              cpsCompile right vars nextSupply
                (fun rightAtom finalSupply =>
                  .letAdd finalSupply leftAtom rightAtom
                    (continuation (.var finalSupply) (finalSupply + 1))))
            (.nat leftValue) outputValue := by
        intro env currentSupply leftAtom targetLeft related'
          envNamesBelow' namesBelow' contextHolds' leftEval' leftRel
        cases leftRel with
        | nat =>
            have extendedContextHolds :
                CPSAtomContextHolds env
                  ((leftAtom, .nat leftValue) :: context) := by
              intro atom contextValue member
              simp only [List.mem_cons] at member
              rcases member with equal | member
              · cases equal
                exact leftEval'
              · exact contextHolds' atom contextValue member
            have rightContinuationCorrect :
                CPSContinuationCorrect sourceEnv vars
                  ((leftAtom, .nat leftValue) :: context)
                  (fun rightAtom finalSupply =>
                    .letAdd finalSupply leftAtom rightAtom
                      (continuation (.var finalSupply) (finalSupply + 1)))
                  (.nat rightValue) outputValue := by
              simpa [CPSContinuationCorrect] using
                (cpsContinuationCorrect_letAdd sourceEnv vars context
                  leftAtom leftValue rightValue continuation outputValue
                  continuationCorrect)
            obtain ⟨result, resultEval, resultRel⟩ :=
              ihRight related' envNamesBelow' namesBelow'
                ((leftAtom, .nat leftValue) :: context)
                extendedContextHolds
                (fun rightAtom finalSupply =>
                  .letAdd finalSupply leftAtom rightAtom
                    (continuation (.var finalSupply) (finalSupply + 1)))
                rightContinuationCorrect
            exact ⟨result, by simpa [cpsCompile] using resultEval, resultRel⟩
      obtain ⟨targetValue, resultEval, resultRel⟩ :=
        ihLeft related envNamesBelow namesBelow context contextHolds
          (fun leftAtom nextSupply => cpsGuard leftAtom (
            cpsCompile right vars nextSupply
              (fun rightAtom finalSupply =>
                .letAdd finalSupply leftAtom rightAtom
                  (continuation (.var finalSupply) (finalSupply + 1)))))
          (cpsContinuationCorrect_guard leftContinuationCorrect)
      exact ⟨targetValue, by simpa [cpsCompile] using resultEval, resultRel⟩
  | letE sourceEnv bound body boundValue result boundEval bodyEval ihBound
      ihBody =>
      have boundContinuationCorrect :
          CPSContinuationCorrect sourceEnv vars context
            (fun atom nextSupply =>
              .letVal nextSupply atom
                (cpsCompile body (nextSupply :: vars) (nextSupply + 1)
                  continuation))
            boundValue outputValue := by
        intro env currentSupply atom targetBound related'
          envNamesBelow' namesBelow' contextHolds' atomEval valueRel
        have fresh : currentSupply ∉ vars := by
          intro member
          have below := namesBelow' currentSupply member
          omega
        have relatedBody :
            FEnvCPSRel (.cons boundValue sourceEnv)
              (.bind currentSupply targetBound env) (currentSupply :: vars) :=
          .cons boundValue sourceEnv env targetBound currentSupply vars
            fresh valueRel related'
        have namesBody :
            CPSNamesBelow (.bind currentSupply targetBound env)
              (currentSupply + 1) := by
          apply cpsNamesBelow_bind envNamesBelow'
          omega
        have varsBody := varsBelow_cons vars currentSupply namesBelow'
        have continuationBody :=
          cpsContinuationCorrect_lift sourceEnv vars context continuation
            result outputValue boundValue currentSupply fresh
            continuationCorrect
        obtain ⟨bodyResult, bodyResultEval, bodyResultRel⟩ :=
          ihBody relatedBody namesBody varsBody context
            (cpsAtomContextHolds_bind env context currentSupply targetBound
              envNamesBelow' contextHolds')
            continuation continuationBody
        exact ⟨bodyResult,
          .letVal env currentSupply atom
            (cpsCompile body (currentSupply :: vars) (currentSupply + 1)
              continuation)
            targetBound bodyResult (by simpa using atomEval) bodyResultEval,
          bodyResultRel⟩
      obtain ⟨targetValue, resultEval, resultRel⟩ :=
        ihBound related envNamesBelow namesBelow context contextHolds
          (fun atom nextSupply =>
            .letVal nextSupply atom
              (cpsCompile body (nextSupply :: vars) (nextSupply + 1)
                continuation))
          boundContinuationCorrect
      exact ⟨targetValue, by simpa [cpsCompile] using resultEval, resultRel⟩
  | ifZero sourceEnv test yes no result testEval branchEval ihTest ihBranch =>
      have testContinuationCorrect :
          CPSContinuationCorrect sourceEnv vars context
            (fun testAtom nextSupply =>
              .branchZero testAtom
                (cpsCompile yes vars nextSupply continuation)
                (cpsCompile no vars nextSupply continuation))
            (.nat 0) outputValue := by
        intro env currentSupply testAtom targetTest related'
          envNamesBelow' namesBelow' contextHolds' testAtomEval testRel
        cases testRel with
        | nat =>
            obtain ⟨result, branchEval', resultRel⟩ :=
              ihBranch related' envNamesBelow' namesBelow'
                context contextHolds' continuation continuationCorrect
            exact ⟨result,
              .branchZero env testAtom
                (cpsCompile yes vars currentSupply continuation)
                (cpsCompile no vars currentSupply continuation) result
                (by simpa using testAtomEval) branchEval',
              resultRel⟩
      obtain ⟨result, evaluation', resultRel⟩ :=
        ihTest related envNamesBelow namesBelow context contextHolds
          (fun testAtom nextSupply =>
            .branchZero testAtom
              (cpsCompile yes vars nextSupply continuation)
              (cpsCompile no vars nextSupply continuation))
          testContinuationCorrect
      exact ⟨result, by simpa [cpsCompile] using evaluation', resultRel⟩
  | ifNonzero sourceEnv test yes no testValue result testEval nonzero branchEval
      ihTest ihBranch =>
      cases testValue with
      | zero => contradiction
      | succ testValue =>
          have testContinuationCorrect :
              CPSContinuationCorrect sourceEnv vars context
                (fun testAtom nextSupply =>
                  .branchZero testAtom
                    (cpsCompile yes vars nextSupply continuation)
                    (cpsCompile no vars nextSupply continuation))
                (.nat (testValue + 1)) outputValue := by
            intro env currentSupply testAtom targetTest related'
              envNamesBelow' namesBelow' contextHolds' testAtomEval testRel
            cases testRel with
            | nat =>
                obtain ⟨result, branchEval', resultRel⟩ :=
                  ihBranch related' envNamesBelow' namesBelow'
                    context contextHolds' continuation continuationCorrect
                exact ⟨result,
                  .branchNonzero env testAtom
                    (cpsCompile yes vars currentSupply continuation)
                    (cpsCompile no vars currentSupply continuation)
                    testValue result (by simpa using testAtomEval)
                    branchEval',
                  resultRel⟩
          obtain ⟨result, evaluation', resultRel⟩ :=
            ihTest related envNamesBelow namesBelow context
              contextHolds
              (fun testAtom nextSupply =>
                .branchZero testAtom
                  (cpsCompile yes vars nextSupply continuation)
                  (cpsCompile no vars nextSupply continuation))
              testContinuationCorrect
          exact ⟨result, by simpa [cpsCompile] using evaluation', resultRel⟩
  | letRec sourceEnv fn body result bodyEval ihBody =>
      let recursiveSourceValue := FValue.recClosure fn sourceEnv
      let recursiveTargetValue :=
        CPSValue.recClosure supply (supply + 1) (supply + 2)
          (cpsCompile fn ((supply + 1) :: supply :: vars) (supply + 3)
            (fun value _ => .jump (.var (supply + 2)) value))
          targetEnv
      have fresh : supply ∉ vars := by
        intro member
        have below := namesBelow supply member
        omega
      have recursiveValueRel :
          CPSValueRel recursiveSourceValue recursiveTargetValue :=
        cps_recClosure_value_rel related fn supply envNamesBelow namesBelow
      have relatedBody :
          FEnvCPSRel (.cons recursiveSourceValue sourceEnv)
            (.bind supply recursiveTargetValue targetEnv) (supply :: vars) :=
        .cons recursiveSourceValue sourceEnv targetEnv recursiveTargetValue
          supply vars fresh recursiveValueRel related
      have namesBody :
          CPSNamesBelow (.bind supply recursiveTargetValue targetEnv)
            (supply + 3) := by
        apply cpsNamesBelow_bind
        · exact cpsNamesBelow_mono envNamesBelow (by omega)
        · omega
      have varsBody : varsBelow (supply :: vars) (supply + 3) := by
        intro name member
        simp only [List.mem_cons] at member
        rcases member with rfl | member
        · omega
        · exact Nat.lt_trans (namesBelow name member) (by omega)
      have continuationBody :=
        cpsContinuationCorrect_lift sourceEnv vars context continuation
          result outputValue recursiveSourceValue supply fresh
          continuationCorrect
      obtain ⟨bodyResult, bodyResultEval, bodyResultRel⟩ :=
        ihBody relatedBody namesBody varsBody context
          (cpsAtomContextHolds_bind targetEnv context supply
            recursiveTargetValue envNamesBelow contextHolds)
          continuation continuationBody
      have compiledEval :
          CPSBigEval targetEnv
            (.letRecFun supply (supply + 1) (supply + 2)
              (cpsCompile fn ((supply + 1) :: supply :: vars) (supply + 3)
                (fun value _ => .jump (.var (supply + 2)) value))
              (cpsCompile body (supply :: vars) (supply + 3) continuation))
            bodyResult :=
        .letRecFun targetEnv supply (supply + 1) (supply + 2)
          (cpsCompile fn ((supply + 1) :: supply :: vars) (supply + 3)
            (fun value _ => .jump (.var (supply + 2)) value))
          (cpsCompile body (supply :: vars) (supply + 3) continuation)
          bodyResult bodyResultEval
      exact ⟨bodyResult, by simpa [cpsCompile] using compiledEval,
        bodyResultRel⟩
  | appClosure sourceEnv fn arg body captured argument result fnEval argEval
      bodyEval ihFn ihArg ihBody =>
      have functionContinuationCorrect :
          CPSContinuationCorrect sourceEnv vars context
            (fun fnAtom fnSupply =>
              cpsCompile arg vars fnSupply
                (fun argAtom argSupply =>
                  .letCont argSupply (argSupply + 1)
                    (continuation (.var (argSupply + 1)) (argSupply + 2))
                    (.apply fnAtom argAtom (.var argSupply))))
            (.closure body captured) outputValue := by
        intro env fnSupply fnAtom targetFunction relatedFn envNamesFn
          varsBelowFn contextHoldsFn fnAtomEval functionRel
        cases functionRel with
        | closure _ _ capturedTarget argName kontName closureSupply
            capturedVars argNameEq kontNameEq capturedNames
            capturedVarsBelow capturedRelated =>
          let targetFunction :=
            CPSValue.closure argName kontName
              (cpsCompile body (argName :: capturedVars)
                (closureSupply + 3)
                (fun value _ => .jump (.var kontName) value))
              capturedTarget
          have argumentContinuationCorrect :
              CPSContinuationCorrect sourceEnv vars
                ((fnAtom, targetFunction) :: context)
                (fun argAtom argSupply =>
                  .letCont argSupply (argSupply + 1)
                    (continuation (.var (argSupply + 1)) (argSupply + 2))
                    (.apply fnAtom argAtom (.var argSupply)))
                argument outputValue := by
            intro argEnv argSupply argAtom targetArgument relatedArg
              envNamesArg varsBelowArg contextHoldsArg argAtomEval argumentRel
            let continuationBody :=
              continuation (.var (argSupply + 1)) (argSupply + 2)
            let targetContinuation :=
              CPSValue.continuation (argSupply + 1) continuationBody argEnv
            let callEnv :=
              CPSEnv.bind argName targetArgument
                (.bind kontName targetContinuation capturedTarget)
            have argFresh : argName ∉ capturedVars := by
              intro member
              have below := capturedVarsBelow argName member
              omega
            have kontFresh : kontName ∉ capturedVars := by
              intro member
              have below := capturedVarsBelow kontName member
              omega
            have callRelated :
                FEnvCPSRel (.cons argument captured)
                  (.bind argName targetArgument
                    (.bind kontName targetContinuation capturedTarget))
                  (argName :: capturedVars) :=
              .cons argument captured
                (.bind kontName targetContinuation capturedTarget)
                targetArgument argName capturedVars argFresh argumentRel
                (.skip captured capturedTarget kontName targetContinuation
                  capturedVars kontFresh capturedRelated)
            have callNames :
                CPSNamesBelow callEnv (closureSupply + 3) := by
              exact .bind argName targetArgument
                (.bind kontName targetContinuation capturedTarget)
                (closureSupply + 3) (by omega)
                (.bind kontName targetContinuation capturedTarget
                  (closureSupply + 3) (by omega)
                  (cpsNamesBelow_mono capturedNames (by omega)))
            have callVars : varsBelow (argName :: capturedVars)
                (closureSupply + 3) := by
              intro name member
              simp only [List.mem_cons] at member
              rcases member with equal | member
              · subst name
                omega
              · exact Nat.lt_trans (capturedVarsBelow name member) (by omega)
            have bodyContext :
                CPSAtomContextHolds callEnv
                  [(.var kontName, targetContinuation)] := by
              intro atom target member
              simp only [List.mem_singleton] at member
              cases member
              simp [callEnv, cpsAtomValue, cpsLookup, argNameEq,
                kontNameEq]
            have bodyContinuationCorrect :
                CPSContinuationCorrect (.cons argument captured)
                  (argName :: capturedVars)
                  [(.var kontName, targetContinuation)]
                  (fun value _ => .jump (.var kontName) value)
                  result outputValue := by
              intro bodyEnv bodySupply valueAtom targetValue bodyRelated
                bodyNames bodyVars bodyContextHolds valueEval valueRel
              have targetKontEval :=
                bodyContextHolds (.var kontName) targetContinuation (by simp)
              have outerFresh : argSupply + 1 ∉ vars := by
                intro member
                have below := varsBelowArg (argSupply + 1) member
                omega
              have outerRelated :
                  FEnvCPSRel sourceEnv
                    (.bind (argSupply + 1) targetValue argEnv) vars :=
                .skip sourceEnv argEnv (argSupply + 1) targetValue vars
                  outerFresh relatedArg
              have outerNames :
                  CPSNamesBelow
                    (.bind (argSupply + 1) targetValue argEnv)
                    (argSupply + 2) := by
                exact .bind (argSupply + 1) targetValue argEnv
                  (argSupply + 2) (by omega)
                  (cpsNamesBelow_mono envNamesArg (by omega))
              have envNamesNext :
                  CPSNamesBelow argEnv (argSupply + 1) :=
                cpsNamesBelow_mono envNamesArg (Nat.le_succ argSupply)
              have outerContext :
                  CPSAtomContextHolds
                    (.bind (argSupply + 1) targetValue argEnv) context := by
                apply cpsAtomContextHolds_bind
                · exact envNamesNext
                · intro atom contextValue member
                  exact contextHoldsArg atom contextValue
                    (List.mem_cons_of_mem _ member)
              obtain ⟨finalValue, finalEval, finalRel⟩ :=
                continuationCorrect
                  (.bind (argSupply + 1) targetValue argEnv)
                  (argSupply + 2) (.var (argSupply + 1)) targetValue
                  outerRelated outerNames
                  (varsBelow_mono varsBelowArg (by omega))
                  outerContext
                  (by simp [cpsAtomValue, cpsLookup]) valueRel
              exact ⟨finalValue,
                .jumpContinuation bodyEnv (.var kontName) valueAtom
                  (argSupply + 1) continuationBody argEnv finalValue
                  targetValue targetKontEval valueEval
                  (by simpa [continuationBody] using finalEval),
                finalRel⟩
            obtain ⟨bodyTarget, bodyEvalTarget, bodyResultRel⟩ :=
              ihBody callRelated callNames callVars
                [(.var kontName, targetContinuation)] bodyContext
                (fun value _ => .jump (.var kontName) value)
                bodyContinuationCorrect
            have functionAtomEval :
                cpsAtomValue argEnv fnAtom = some targetFunction :=
              contextHoldsArg fnAtom targetFunction (by simp)
            have functionAtomStable :
                cpsAtomValue (.bind argSupply targetContinuation argEnv)
                    fnAtom = some targetFunction := by
              rw [cpsAtomValue_bind_neq]
              · exact functionAtomEval
              · intro name atomEq
                subst fnAtom
                have below := cpsLookup_nameBelow envNamesArg functionAtomEval
                omega
            have argumentAtomStable :
                cpsAtomValue (.bind argSupply targetContinuation argEnv)
                    argAtom = some targetArgument := by
              rw [cpsAtomValue_bind_neq]
              · exact argAtomEval
              · intro name atomEq
                subst argAtom
                have below := cpsLookup_nameBelow envNamesArg argAtomEval
                omega
            have applicationEval :
                CPSBigEval (.bind argSupply targetContinuation argEnv)
                  (.apply fnAtom argAtom (.var argSupply)) bodyTarget := by
              exact .applyClosure
                (.bind argSupply targetContinuation argEnv)
                fnAtom argAtom (.var argSupply) argName kontName
                (cpsCompile body (argName :: capturedVars)
                  (closureSupply + 3)
                  (fun value _ => .jump (.var kontName) value))
                capturedTarget targetArgument targetContinuation bodyTarget
                (by simpa using functionAtomStable)
                (by simpa using argumentAtomStable)
                (by simp [cpsAtomValue, cpsLookup])
                (by simpa [callEnv] using bodyEvalTarget)
            exact ⟨bodyTarget,
              .letCont argEnv argSupply (argSupply + 1) continuationBody
                (.apply fnAtom argAtom (.var argSupply)) bodyTarget
                applicationEval,
              bodyResultRel⟩
          have functionContext :
              CPSAtomContextHolds env
                ((fnAtom, targetFunction) :: context) := by
            intro atom contextValue member
            simp only [List.mem_cons] at member
            rcases member with equal | member
            · cases equal
              exact fnAtomEval
            · exact contextHoldsFn atom contextValue member
          obtain ⟨targetResult, argumentEvalTarget, resultRel⟩ :=
            ihArg relatedFn envNamesFn varsBelowFn
              ((fnAtom, targetFunction) :: context)
              functionContext
              (fun argAtom argSupply =>
                .letCont argSupply (argSupply + 1)
                  (continuation (.var (argSupply + 1)) (argSupply + 2))
                  (.apply fnAtom argAtom (.var argSupply)))
              argumentContinuationCorrect
          exact ⟨targetResult,
            by simpa [cpsCompile] using argumentEvalTarget,
            resultRel⟩
      obtain ⟨targetResult, compiledEval, resultRel⟩ :=
        ihFn related envNamesBelow namesBelow context contextHolds
          (fun fnAtom fnSupply =>
            cpsCompile arg vars fnSupply
              (fun argAtom argSupply =>
                .letCont argSupply (argSupply + 1)
                  (continuation (.var (argSupply + 1)) (argSupply + 2))
                  (.apply fnAtom argAtom (.var argSupply))))
          functionContinuationCorrect
      exact ⟨targetResult, by simpa [cpsCompile] using compiledEval, resultRel⟩
  | appRecClosure sourceEnv fn arg body captured argument result fnEval argEval
      bodyEval ihFn ihArg ihBody =>
      have functionContinuationCorrect :
          CPSContinuationCorrect sourceEnv vars context
            (fun fnAtom fnSupply =>
              cpsCompile arg vars fnSupply
                (fun argAtom argSupply =>
                  .letCont argSupply (argSupply + 1)
                    (continuation (.var (argSupply + 1)) (argSupply + 2))
                    (.apply fnAtom argAtom (.var argSupply))))
            (.recClosure body captured) outputValue := by
        intro env fnSupply fnAtom targetFunction relatedFn envNamesFn
          varsBelowFn contextHoldsFn fnAtomEval functionRel
        cases functionRel with
        | recClosure _ _ capturedTarget fnName argName kontName closureSupply
            capturedVars fnNameEq argNameEq kontNameEq capturedNames
            capturedVarsBelow capturedRelated =>
          let targetFunction :=
            CPSValue.recClosure fnName argName kontName
              (cpsCompile body (argName :: fnName :: capturedVars)
                (closureSupply + 3)
                (fun value _ => .jump (.var kontName) value))
              capturedTarget
          have selfRelated :
              CPSValueRel (.recClosure body captured) targetFunction :=
            .recClosure body captured capturedTarget fnName argName kontName
              closureSupply capturedVars fnNameEq argNameEq kontNameEq
              capturedNames capturedVarsBelow capturedRelated
          have argumentContinuationCorrect :
              CPSContinuationCorrect sourceEnv vars
                ((fnAtom, targetFunction) :: context)
                (fun argAtom argSupply =>
                  .letCont argSupply (argSupply + 1)
                    (continuation (.var (argSupply + 1)) (argSupply + 2))
                    (.apply fnAtom argAtom (.var argSupply)))
                argument outputValue := by
            intro argEnv argSupply argAtom targetArgument relatedArg
              envNamesArg varsBelowArg contextHoldsArg argAtomEval argumentRel
            let continuationBody :=
              continuation (.var (argSupply + 1)) (argSupply + 2)
            let targetContinuation :=
              CPSValue.continuation (argSupply + 1) continuationBody argEnv
            let callEnv :=
              CPSEnv.bind argName targetArgument
                (.bind fnName targetFunction
                  (.bind kontName targetContinuation capturedTarget))
            have fnFresh : fnName ∉ capturedVars := by
              intro member
              have below := capturedVarsBelow fnName member
              omega
            have kontFresh : kontName ∉ capturedVars := by
              intro member
              have below := capturedVarsBelow kontName member
              omega
            have argFresh : argName ∉ fnName :: capturedVars := by
              intro member
              simp only [List.mem_cons] at member
              rcases member with equal | member
              · subst argName
                omega
              · have below := capturedVarsBelow argName member
                omega
            have recursiveRelated :
                FEnvCPSRel
                  (.cons argument (.cons (.recClosure body captured) captured))
                  (.bind argName targetArgument
                    (.bind fnName targetFunction
                      (.bind kontName targetContinuation capturedTarget)))
                  (argName :: fnName :: capturedVars) := by
              have capturedWithKont :
                  FEnvCPSRel captured
                    (.bind kontName targetContinuation capturedTarget)
                    capturedVars :=
                .skip captured capturedTarget kontName targetContinuation
                  capturedVars kontFresh capturedRelated
              have recursiveWithKont :
                  FEnvCPSRel
                    (.cons (.recClosure body captured) captured)
                    (.bind fnName targetFunction
                      (.bind kontName targetContinuation capturedTarget))
                    (fnName :: capturedVars) :=
                .cons (.recClosure body captured) captured
                  (.bind kontName targetContinuation capturedTarget)
                  targetFunction fnName capturedVars fnFresh selfRelated
                  capturedWithKont
              exact .cons argument (.cons (.recClosure body captured) captured)
                (.bind fnName targetFunction
                  (.bind kontName targetContinuation capturedTarget))
                targetArgument argName (fnName :: capturedVars) argFresh
                argumentRel recursiveWithKont
            have callNames : CPSNamesBelow callEnv (closureSupply + 3) := by
              have kontNames :
                  CPSNamesBelow
                    (.bind kontName targetContinuation capturedTarget)
                    (closureSupply + 3) :=
                .bind kontName targetContinuation capturedTarget
                  (closureSupply + 3) (by omega)
                  (cpsNamesBelow_mono capturedNames (by omega))
              have fnNames :
                  CPSNamesBelow
                    (.bind fnName targetFunction
                      (.bind kontName targetContinuation capturedTarget))
                    (closureSupply + 3) :=
                .bind fnName targetFunction
                  (.bind kontName targetContinuation capturedTarget)
                  (closureSupply + 3) (by omega) kontNames
              exact .bind argName targetArgument
                (.bind fnName targetFunction
                  (.bind kontName targetContinuation capturedTarget))
                (closureSupply + 3) (by omega) fnNames
            have callVars :
                varsBelow (argName :: fnName :: capturedVars)
                  (closureSupply + 3) := by
              intro name member
              simp only [List.mem_cons] at member
              rcases member with equal | member
              · subst name
                omega
              · rcases member with equal | member
                · subst name
                  omega
                · exact Nat.lt_trans (capturedVarsBelow name member) (by omega)
            have bodyContext :
                CPSAtomContextHolds callEnv
                  [(.var kontName, targetContinuation)] := by
              intro atom target member
              simp only [List.mem_singleton] at member
              cases member
              simp [callEnv, cpsAtomValue, cpsLookup, fnNameEq,
                argNameEq, kontNameEq]
            have bodyContinuationCorrect :
                CPSContinuationCorrect
                  (.cons argument (.cons (.recClosure body captured) captured))
                  (argName :: fnName :: capturedVars)
                  [(.var kontName, targetContinuation)]
                  (fun value _ => .jump (.var kontName) value)
                  result outputValue := by
              intro bodyEnv bodySupply valueAtom targetValue bodyRelated
                bodyNames bodyVars bodyContextHolds valueEval valueRel
              have targetKontEval :=
                bodyContextHolds (.var kontName) targetContinuation (by simp)
              have outerFresh : argSupply + 1 ∉ vars := by
                intro member
                have below := varsBelowArg (argSupply + 1) member
                omega
              have outerRelated :
                  FEnvCPSRel sourceEnv
                    (.bind (argSupply + 1) targetValue argEnv) vars :=
                .skip sourceEnv argEnv (argSupply + 1) targetValue vars
                  outerFresh relatedArg
              have outerNames :
                  CPSNamesBelow
                    (.bind (argSupply + 1) targetValue argEnv)
                    (argSupply + 2) := by
                exact .bind (argSupply + 1) targetValue argEnv
                  (argSupply + 2) (by omega)
                  (cpsNamesBelow_mono envNamesArg (by omega))
              have envNamesNext :
                  CPSNamesBelow argEnv (argSupply + 1) :=
                cpsNamesBelow_mono envNamesArg (Nat.le_succ argSupply)
              have outerContext :
                  CPSAtomContextHolds
                    (.bind (argSupply + 1) targetValue argEnv) context := by
                apply cpsAtomContextHolds_bind
                · exact envNamesNext
                · intro atom contextValue member
                  exact contextHoldsArg atom contextValue
                    (List.mem_cons_of_mem _ member)
              obtain ⟨finalValue, finalEval, finalRel⟩ :=
                continuationCorrect
                  (.bind (argSupply + 1) targetValue argEnv)
                  (argSupply + 2) (.var (argSupply + 1)) targetValue
                  outerRelated outerNames
                  (varsBelow_mono varsBelowArg (by omega))
                  outerContext
                  (by simp [cpsAtomValue, cpsLookup]) valueRel
              exact ⟨finalValue,
                .jumpContinuation bodyEnv (.var kontName) valueAtom
                  (argSupply + 1) continuationBody argEnv finalValue
                  targetValue targetKontEval valueEval
                  (by simpa [continuationBody] using finalEval),
                finalRel⟩
            obtain ⟨bodyTarget, bodyEvalTarget, bodyResultRel⟩ :=
              ihBody recursiveRelated callNames callVars
                [(.var kontName, targetContinuation)] bodyContext
                (fun value _ => .jump (.var kontName) value)
                bodyContinuationCorrect
            have functionAtomEval :
                cpsAtomValue argEnv fnAtom = some targetFunction :=
              contextHoldsArg fnAtom targetFunction (by simp)
            have functionAtomStable :
                cpsAtomValue (.bind argSupply targetContinuation argEnv)
                    fnAtom = some targetFunction := by
              rw [cpsAtomValue_bind_neq]
              · exact functionAtomEval
              · intro name atomEq
                subst fnAtom
                have below := cpsLookup_nameBelow envNamesArg functionAtomEval
                omega
            have argumentAtomStable :
                cpsAtomValue (.bind argSupply targetContinuation argEnv)
                    argAtom = some targetArgument := by
              rw [cpsAtomValue_bind_neq]
              · exact argAtomEval
              · intro name atomEq
                subst argAtom
                have below := cpsLookup_nameBelow envNamesArg argAtomEval
                omega
            have applicationEval :
                CPSBigEval (.bind argSupply targetContinuation argEnv)
                  (.apply fnAtom argAtom (.var argSupply)) bodyTarget := by
              exact .applyRecClosure
                (.bind argSupply targetContinuation argEnv)
                fnAtom argAtom (.var argSupply) fnName argName kontName
                (cpsCompile body (argName :: fnName :: capturedVars)
                  (closureSupply + 3)
                  (fun value _ => .jump (.var kontName) value))
                capturedTarget targetArgument targetContinuation bodyTarget
                (by simpa using functionAtomStable)
                (by simpa using argumentAtomStable)
                (by simp [cpsAtomValue, cpsLookup])
                (by simpa [callEnv] using bodyEvalTarget)
            exact ⟨bodyTarget,
              .letCont argEnv argSupply (argSupply + 1) continuationBody
                (.apply fnAtom argAtom (.var argSupply)) bodyTarget
                applicationEval,
              bodyResultRel⟩
          have functionContext :
              CPSAtomContextHolds env
                ((fnAtom, targetFunction) :: context) := by
            intro atom contextValue member
            simp only [List.mem_cons] at member
            rcases member with equal | member
            · cases equal
              exact fnAtomEval
            · exact contextHoldsFn atom contextValue member
          obtain ⟨targetResult, argumentEvalTarget, resultRel⟩ :=
            ihArg relatedFn envNamesFn varsBelowFn
              ((fnAtom, targetFunction) :: context)
              functionContext
              (fun argAtom argSupply =>
                .letCont argSupply (argSupply + 1)
                  (continuation (.var (argSupply + 1)) (argSupply + 2))
                  (.apply fnAtom argAtom (.var argSupply)))
              argumentContinuationCorrect
          exact ⟨targetResult,
            by simpa [cpsCompile] using argumentEvalTarget, resultRel⟩
      obtain ⟨targetResult, compiledEval, resultRel⟩ :=
        ihFn related envNamesBelow namesBelow context contextHolds
          (fun fnAtom fnSupply =>
            cpsCompile arg vars fnSupply
              (fun argAtom argSupply =>
                .letCont argSupply (argSupply + 1)
                  (continuation (.var (argSupply + 1)) (argSupply + 2))
                  (.apply fnAtom argAtom (.var argSupply))))
          functionContinuationCorrect
      exact ⟨targetResult, by simpa [cpsCompile] using compiledEval, resultRel⟩

theorem cpsTransform_eval_preservation
    (evaluation : FEval FEnv.nil expr sourceValue) :
    ∃ targetValue,
      CPSBigEval CPSEnv.nil (cpsTransform expr) targetValue ∧
      CPSValueRel sourceValue targetValue := by
  have continuationCorrect :
      CPSContinuationCorrect FEnv.nil [] [] (fun atom _ =>
        .jump .halt atom) sourceValue sourceValue := by
    intro env supply atom targetValue related envNamesBelow namesBelow
      contextHolds atomEval valueRel
    exact ⟨targetValue,
      .jumpHalt env .halt atom targetValue rfl atomEval,
      valueRel⟩
  obtain ⟨targetValue, targetEval, valueRel⟩ :=
    cpsCompile_eval_preservation evaluation (.nil .nil) (.nil 0)
      (by intro name member; simp at member) []
      (by intro atom value member; simp at member)
      (fun atom _ => .jump .halt atom) continuationCorrect
  exact ⟨targetValue, by simpa [cpsTransform] using targetEval, valueRel⟩

def cpsNestedApplication : FExpr :=
  .app
    (.lam
      (.app (.lam (.add (.var 0) (.int 3))) (.var 0)))
    (.app (.lam (.int 4)) (.int 5))

theorem cpsNestedApplication_source :
    FEval FEnv.nil cpsNestedApplication (.nat 7) := by
  let outerBodyEnv : FEnv := FEnv.cons (.nat 4) FEnv.nil
  let innerBody : FExpr := .add (.var 0) (.int 3)
  let innerFunction : FExpr := .lam innerBody
  let argumentEval :
      FEval outerBodyEnv (.var 0) (.nat 4) :=
    .var outerBodyEnv 0 (.nat 4) rfl
  let bodyEval :
      FEval (.cons (.nat 4) outerBodyEnv) innerBody (.nat 7) :=
    .add (.cons (.nat 4) outerBodyEnv) (.var 0) (.int 3) 4 3
      (.var _ 0 (.nat 4) rfl) (.int _ 3)
  let outerBodyEval :
      FEval outerBodyEnv (.app innerFunction (.var 0)) (.nat 7) :=
    .appClosure outerBodyEnv innerFunction (.var 0) innerBody outerBodyEnv
      (.nat 4) (.nat 7) (.lam outerBodyEnv innerBody) argumentEval bodyEval
  let innerApplication : FExpr := .app (.lam (.int 4)) (.int 5)
  let innerApplicationEval :
      FEval FEnv.nil innerApplication (.nat 4) :=
    .appClosure FEnv.nil (.lam (.int 4)) (.int 5) (.int 4) FEnv.nil
      (.nat 5) (.nat 4) (.lam FEnv.nil (.int 4)) (.int FEnv.nil 5)
      (.int (.cons (.nat 5) FEnv.nil) 4)
  change FEval FEnv.nil
    (.app
      (.lam (.app innerFunction (.var 0)))
      innerApplication)
    (.nat 7)
  exact .appClosure FEnv.nil
    (.lam (.app innerFunction (.var 0))) innerApplication
    (.app innerFunction (.var 0)) FEnv.nil
    (.nat 4) (.nat 7)
    (.lam FEnv.nil (.app innerFunction (.var 0)))
    innerApplicationEval outerBodyEval

theorem cpsNestedApplication_preserved :
    ∃ targetValue,
      CPSBigEval CPSEnv.nil (cpsTransform cpsNestedApplication) targetValue ∧
      CPSValueRel (.nat 7) targetValue :=
  cpsTransform_eval_preservation cpsNestedApplication_source

theorem cpsNestedApplication_result :
    evalCPS 300 CPSEnv.nil (cpsTransform cpsNestedApplication) =
      some (.nat 7) := by
  rfl

theorem closedNestedRecursiveCalls_general_preserved :
    ∃ targetValue,
      CPSBigEval CPSEnv.nil (cpsTransform closedNestedRecursiveCalls)
        targetValue ∧
      CPSValueRel (.nat 23) targetValue :=
  cpsTransform_eval_preservation closedNestedRecursiveCalls_source

theorem cpsTransform_applicationFreeForm_preserves
    (form : CPSApplicationFreeForm expr)
    (evaluation : FEval FEnv.nil expr sourceValue) :
    ∃ targetValue,
      CPSBigEval CPSEnv.nil (cpsTransform expr) targetValue ∧
      CPSValueRel sourceValue targetValue := by
  have continuationCorrect :
      CPSContinuationCorrect FEnv.nil [] [] (fun atom _ =>
        .jump .halt atom) sourceValue sourceValue := by
    intro env supply atom targetValue related envNamesBelow namesBelow
      contextHolds atomEval valueRel
    exact ⟨targetValue,
      .jumpHalt env .halt atom targetValue rfl atomEval,
      valueRel⟩
  obtain ⟨targetValue, targetEval, valueRel⟩ :=
    cpsCompile_applicationFreeForm_preservation form evaluation
      (.nil .nil) (.nil 0) (by intro name member; simp at member) []
      (by intro atom value member; simp at member)
      (fun atom _ => .jump .halt atom) continuationCorrect
  exact ⟨targetValue, by simpa [cpsTransform] using targetEval, valueRel⟩

theorem cpsTransform_numericForm_preserves
    (form : CPSNumericForm expr)
    (evaluation : FEval FEnv.nil expr sourceValue) :
    ∃ targetValue,
      CPSBigEval CPSEnv.nil (cpsTransform expr) targetValue ∧
      CPSValueRel sourceValue targetValue := by
  have continuationCorrect :
      CPSContinuationCorrect FEnv.nil [] [] (fun atom _ =>
        .jump .halt atom) sourceValue sourceValue := by
    intro env supply atom targetValue related envNamesBelow namesBelow
      contextHolds atomEval valueRel
    exact ⟨targetValue,
      .jumpHalt env .halt atom targetValue rfl atomEval,
      valueRel⟩
  obtain ⟨targetValue, targetEval, valueRel⟩ :=
    cpsCompile_numericForm_preservation form evaluation (.nil .nil)
      (.nil 0) (by intro name member; simp at member) []
      (by intro atom value member; simp at member)
      (fun atom _ => .jump .halt atom) continuationCorrect
  exact ⟨targetValue, by simpa [cpsTransform] using targetEval, valueRel⟩

theorem cpsConstantFunctionContinuationCorrect
    (constant : Nat) :
    CPSContinuationCorrect FEnv.nil [] [(.var 0,
      .closure 1 2
        (cpsCompile (.int constant) [1] 3
          (fun value _ => .jump (.var 2) value))
        CPSEnv.nil)]
      (fun atom supply =>
        .letCont supply (supply + 1)
          (.jump .halt (.var (supply + 1)))
          (.apply (.var 0) atom (.var supply)))
      inputValue (.nat constant) := by
  intro env supply atom targetValue related envNamesBelow namesBelow
    contextHolds atomEval valueRel
  let functionBody :=
    cpsCompile (.int constant) [1] 3
      (fun value _ => .jump (.var 2) value)
  let functionValue := CPSValue.closure 1 2 functionBody CPSEnv.nil
  let continuationBody := CPSExpr.jump .halt (.var (supply + 1))
  let continuationValue :=
    CPSValue.continuation (supply + 1) continuationBody env
  let extendedEnv := CPSEnv.bind supply continuationValue env
  have extendedNamesBelow :
      CPSNamesBelow extendedEnv (supply + 1) := by
    exact .bind supply continuationValue (env) (supply + 1) (by omega)
      (cpsNamesBelow_mono envNamesBelow (by omega))
  have functionEval :
      cpsAtomValue extendedEnv (.var 0) = some functionValue := by
    have stable := cpsAtomContextHolds_bind env
      [(.var 0, functionValue)] supply continuationValue envNamesBelow
      (by
        intro contextAtom contextValue member
        simp only [List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at member
        rcases member with ⟨rfl, rfl⟩
        have atomHolds := contextHolds (.var 0) functionValue
          (by simp [functionValue, functionBody])
        simpa [functionValue, functionBody] using atomHolds)
    exact stable (.var 0) functionValue (by simp)
  have argumentEval :
      cpsAtomValue extendedEnv atom = some targetValue := by
    have stable :
        cpsAtomValue extendedEnv atom = cpsAtomValue env atom := by
      apply cpsAtomValue_bind_neq
      intro name atomEq
      subst atom
      have nameBelow := cpsLookup_nameBelow envNamesBelow atomEval
      omega
    rw [stable]
    exact atomEval
  have kontEval :
      cpsAtomValue
        (.bind 1 targetValue (.bind 2 continuationValue CPSEnv.nil))
        (.var 2) = some continuationValue := by
    simp [cpsAtomValue, cpsLookup]
  have continuationBodyEval :
      CPSBigEval (.bind (supply + 1) (.nat constant) env)
        continuationBody (.nat constant) := by
    exact .jumpHalt
      (.bind (supply + 1) (.nat constant) env)
      .halt (.var (supply + 1)) (.nat constant) rfl (by
        simp [cpsAtomValue, cpsLookup])
  have functionBodyEval :
      CPSBigEval
        (.bind 1 targetValue (.bind 2 continuationValue CPSEnv.nil))
        functionBody (.nat constant) := by
    change CPSBigEval
      (.bind 1 targetValue (.bind 2 continuationValue CPSEnv.nil))
      (.jump (.var 2) (.int constant)) (.nat constant)
    exact .jumpContinuation
      (.bind 1 targetValue (.bind 2 continuationValue CPSEnv.nil))
      (.var 2) (.int constant) (supply + 1) continuationBody env
      (.nat constant) (.nat constant) (by
        simpa [continuationValue, continuationBody] using
          (show cpsAtomValue
            (.bind 1 targetValue (.bind 2 continuationValue CPSEnv.nil))
            (.var 2) = some continuationValue from kontEval))
      rfl continuationBodyEval
  have applicationEval :
      CPSBigEval extendedEnv
        (.apply (.var 0) atom (.var supply)) (.nat constant) := by
    exact .applyClosure extendedEnv (.var 0) atom (.var supply)
      1 2 functionBody CPSEnv.nil targetValue continuationValue
      (.nat constant) functionEval argumentEval (by
        simp [cpsAtomValue, cpsLookup, extendedEnv, continuationValue])
      functionBodyEval
  refine ⟨.nat constant, ?_, .nat constant⟩
  exact .letCont env supply (supply + 1)
    (.jump .halt (.var (supply + 1)))
    (.apply (.var 0) atom (.var supply))
    (.nat constant)
    (by simpa [extendedEnv, continuationValue, continuationBody]
      using applicationEval)

theorem cpsConstantFunction_numericArgument_preserves
    (constant argumentValue : Nat) (argument : FExpr)
    (argumentForm : CPSNumericForm argument)
    (argumentEval : FEval FEnv.nil argument (.nat argumentValue)) :
    FEval FEnv.nil
      (.app (.lam (.int constant)) argument) (.nat constant) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform (.app (.lam (.int constant)) argument))
      (.nat constant) ∧
    CPSValueRel (.nat constant) (.nat constant) := by
  let functionBody :=
    cpsCompile (.int constant) [1] 3
      (fun value _ => .jump (.var 2) value)
  let functionValue := CPSValue.closure 1 2 functionBody CPSEnv.nil
  have relatedEnv :
      FEnvCPSRel FEnv.nil (.bind 0 functionValue CPSEnv.nil) [] :=
    .skip FEnv.nil CPSEnv.nil 0 functionValue [] (by simp)
      (.nil CPSEnv.nil)
  have namesBelow : CPSNamesBelow (.bind 0 functionValue CPSEnv.nil) 3 :=
    .bind 0 functionValue CPSEnv.nil 3 (by omega) (.nil 3)
  have contextHolds :
      CPSAtomContextHolds (.bind 0 functionValue CPSEnv.nil)
        [(.var 0, functionValue)] := by
    intro atom value member
    simp only [List.mem_singleton] at member
    cases member
    simp [cpsAtomValue, cpsLookup]
  let argumentContinuation : CPSAtom → Nat → CPSExpr :=
    fun atom supply =>
      .letCont supply (supply + 1)
        (.jump .halt (.var (supply + 1)))
        (.apply (.var 0) atom (.var supply))
  have argumentContinuationCorrect :
      CPSContinuationCorrect FEnv.nil [] [(.var 0, functionValue)]
        argumentContinuation (.nat argumentValue) (.nat constant) :=
    cpsConstantFunctionContinuationCorrect constant
  obtain ⟨targetValue, argumentTargetEval, targetValueRel⟩ :=
    cpsCompile_numericForm_preservation argumentForm argumentEval relatedEnv
      namesBelow (by intro name member; simp at member)
      [(.var 0, functionValue)] contextHolds argumentContinuation
      argumentContinuationCorrect
  have targetValueEq : targetValue = .nat constant := by
    cases targetValueRel
    rfl
  subst targetValue
  have targetEval :
      CPSBigEval CPSEnv.nil
        (cpsTransform (.app (.lam (.int constant)) argument))
        (.nat constant) := by
    change CPSBigEval CPSEnv.nil
      (.letFun 0 1 2 functionBody
        (cpsCompile argument [] 3 argumentContinuation))
      (.nat constant)
    exact .letFun CPSEnv.nil 0 1 2 functionBody
      (cpsCompile argument [] 3 argumentContinuation)
      (.nat constant) argumentTargetEval
  have sourceEval :
      FEval FEnv.nil (.app (.lam (.int constant)) argument)
        (.nat constant) :=
    .appClosure FEnv.nil (.lam (.int constant)) argument (.int constant)
      FEnv.nil (.nat argumentValue) (.nat constant)
      (.lam FEnv.nil (.int constant)) argumentEval
      (.int (.cons (.nat argumentValue) FEnv.nil) constant)
  exact ⟨sourceEval, targetEval, .nat constant⟩

theorem cpsLambdaNumericApplication_preserves
    (argument result : Nat) (body : FExpr)
    (form : CPSNumericForm body)
    (bodyEval :
      FEval (.cons (.nat argument) FEnv.nil) body (.nat result)) :
    FEval FEnv.nil
      (.app (.lam body) (.int argument)) (.nat result) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform (.app (.lam body) (.int argument))) (.nat result) ∧
    CPSValueRel (.nat result) (.nat result) := by
  let functionBody :=
    cpsCompile body [1] 3 (fun value _ => .jump (.var 2) value)
  let functionValue :=
    CPSValue.closure 1 2 functionBody CPSEnv.nil
  let continuationBody := CPSExpr.jump .halt (.var 4)
  let continuationEnv := CPSEnv.bind 0 functionValue CPSEnv.nil
  let continuationValue :=
    CPSValue.continuation 4 continuationBody continuationEnv
  let bodyEnv :=
    CPSEnv.bind 1 (.nat argument)
      (.bind 2 continuationValue CPSEnv.nil)
  have bodyEnvironmentRelated :
      FEnvCPSRel (.cons (.nat argument) FEnv.nil) bodyEnv [1] := by
    exact FEnvCPSRel.cons (.nat argument) FEnv.nil
      (.bind 2 continuationValue CPSEnv.nil) (.nat argument) 1 []
      (by simp) (.nat argument)
      (.skip FEnv.nil CPSEnv.nil 2 continuationValue [] (by simp)
        (.nil CPSEnv.nil))
  have bodyNamesBelow : CPSNamesBelow bodyEnv 3 := by
    exact CPSNamesBelow.bind 1 (.nat argument)
      (.bind 2 continuationValue CPSEnv.nil) 3 (by omega)
      (.bind 2 continuationValue CPSEnv.nil 3 (by omega) (.nil 3))
  have bodyVarsBelow : varsBelow [1] 3 := by
    intro name member
    simp only [List.mem_singleton] at member
    omega
  have bodyContextHolds :
      CPSAtomContextHolds bodyEnv [(.var 2, continuationValue)] := by
    intro atom value member
    simp only [List.mem_singleton] at member
    cases member
    simp [bodyEnv, cpsAtomValue, cpsLookup]
  have continuationCorrect :
      CPSContinuationCorrect (.cons (.nat argument) FEnv.nil) [1]
        [(.var 2, continuationValue)]
        (fun value _ => .jump (.var 2) value)
        (.nat result) (.nat result) := by
    intro env supply atom targetValue related envNamesBelow namesBelow
      contextHolds atomEval valueRel
    cases valueRel
    have kontEval :
        cpsAtomValue env (.var 2) = some continuationValue :=
      contextHolds (.var 2) continuationValue (by simp)
    have continuationBodyEval :
        CPSBigEval (.bind 4 (.nat result) continuationEnv)
          continuationBody (.nat result) := by
      exact .jumpHalt
        (.bind 4 (.nat result) continuationEnv)
        .halt (.var 4) (.nat result) rfl (by
            simp [cpsAtomValue, cpsLookup])
    refine ⟨.nat result, ?_, .nat result⟩
    exact .jumpContinuation env (.var 2) atom 4 continuationBody
      continuationEnv (.nat result) (.nat result) kontEval atomEval
      continuationBodyEval
  obtain ⟨targetBodyValue, targetBodyEval, targetBodyRel⟩ :=
    cpsCompile_numericForm_preservation form bodyEval
      bodyEnvironmentRelated bodyNamesBelow bodyVarsBelow
      [(.var 2, continuationValue)] bodyContextHolds
      (fun value _ => .jump (.var 2) value) continuationCorrect
  have targetBodyNat : targetBodyValue = .nat result := by
    cases targetBodyRel
    rfl
  subst targetBodyValue
  have targetEval :
      CPSBigEval CPSEnv.nil
        (cpsTransform (.app (.lam body) (.int argument)))
        (.nat result) := by
    change CPSBigEval CPSEnv.nil
      (.letFun 0 1 2 functionBody
        (.letCont 3 4 continuationBody
          (.apply (.var 0) (.int argument) (.var 3))))
      (.nat result)
    apply CPSBigEval.letFun
    apply CPSBigEval.letCont
    exact .applyClosure
      (CPSEnv.bind 3
        (.continuation 4 continuationBody
          (CPSEnv.bind 0 functionValue CPSEnv.nil))
        (CPSEnv.bind 0 functionValue CPSEnv.nil))
      (.var 0) (.int argument) (.var 3) 1 2 functionBody CPSEnv.nil
      (.nat argument)
      (.continuation 4 continuationBody
        (CPSEnv.bind 0 functionValue CPSEnv.nil))
      (.nat result)
      (by simp [cpsAtomValue, cpsLookup, functionValue])
      (by simp [cpsAtomValue])
      (by simp [cpsAtomValue, cpsLookup])
      (by simpa [bodyEnv, continuationValue, continuationEnv,
        functionValue] using targetBodyEval)
  exact ⟨.appClosure FEnv.nil (.lam body) (.int argument) body FEnv.nil
      (.nat argument) (.nat result)
      (.lam FEnv.nil body) (.int FEnv.nil argument) bodyEval,
    targetEval, .nat result⟩

theorem cpsLambdaNumericArgument_preserves
    (argumentValue result : Nat) (argument body : FExpr)
    (argumentForm : CPSNumericForm argument)
    (bodyForm : CPSNumericForm body)
    (argumentEval : FEval FEnv.nil argument (.nat argumentValue))
    (bodyEval :
      FEval (.cons (.nat argumentValue) FEnv.nil) body (.nat result)) :
    FEval FEnv.nil (.app (.lam body) argument) (.nat result) ∧
    CPSBigEval CPSEnv.nil (cpsTransform (.app (.lam body) argument))
      (.nat result) ∧
    CPSValueRel (.nat result) (.nat result) := by
  let functionBody :=
    cpsCompile body [1] 3 (fun value _ => .jump (.var 2) value)
  let functionValue := CPSValue.closure 1 2 functionBody CPSEnv.nil
  let argumentEnv := CPSEnv.bind 0 functionValue CPSEnv.nil
  let argumentContinuation : CPSAtom → Nat → CPSExpr :=
    fun atom supply =>
      .letCont supply (supply + 1)
        (.jump .halt (.var (supply + 1)))
        (.apply (.var 0) atom (.var supply))
  have argumentRelated :
      FEnvCPSRel FEnv.nil argumentEnv [] :=
    .skip FEnv.nil CPSEnv.nil 0 functionValue [] (by simp)
      (.nil CPSEnv.nil)
  have argumentNamesBelow : CPSNamesBelow argumentEnv 3 :=
    .bind 0 functionValue CPSEnv.nil 3 (by omega) (.nil 3)
  have argumentContext :
      CPSAtomContextHolds argumentEnv [(.var 0, functionValue)] := by
    intro atom value member
    simp only [List.mem_singleton] at member
    cases member
    simp [argumentEnv, cpsAtomValue, cpsLookup]
  have argumentContinuationCorrect :
      CPSContinuationCorrect FEnv.nil []
        [(.var 0, functionValue)] argumentContinuation
        (.nat argumentValue) (.nat result) := by
    intro env supply atom targetValue related envNamesBelow namesBelow
      contextHolds atomEval valueRel
    cases valueRel with
    | nat =>
        let continuationBody :=
          CPSExpr.jump .halt (.var (supply + 1))
        let continuationValue :=
          CPSValue.continuation (supply + 1) continuationBody env
        let extendedEnv := CPSEnv.bind supply continuationValue env
        let bodyEnv :=
          CPSEnv.bind 1 (.nat argumentValue)
            (.bind 2 continuationValue CPSEnv.nil)
        have functionEval :
            cpsAtomValue extendedEnv (.var 0) = some functionValue := by
          have stable := cpsAtomContextHolds_bind env
            [(.var 0, functionValue)] supply continuationValue envNamesBelow
            (by
              intro contextAtom contextValue member
              simp only [List.mem_cons, List.not_mem_nil, or_false,
                Prod.mk.injEq] at member
              rcases member with ⟨rfl, rfl⟩
              exact contextHolds (.var 0) functionValue
                (by simp [functionValue, functionBody]))
          exact stable (.var 0) functionValue (by simp)
        have argumentAtomEval :
            cpsAtomValue extendedEnv atom = some (.nat argumentValue) := by
          have stable :
              cpsAtomValue extendedEnv atom = cpsAtomValue env atom := by
            apply cpsAtomValue_bind_neq
            intro name atomEq
            subst atom
            have nameBelow := cpsLookup_nameBelow envNamesBelow atomEval
            omega
          rw [stable]
          simpa using atomEval
        have continuationNamesBelow :
            CPSNamesBelow extendedEnv (supply + 1) :=
          .bind supply continuationValue env (supply + 1) (by omega)
            (cpsNamesBelow_mono envNamesBelow (by omega))
        have bodyRelated :
            FEnvCPSRel (.cons (.nat argumentValue) FEnv.nil)
              bodyEnv [1] := by
          exact .cons (.nat argumentValue) FEnv.nil
            (.bind 2 continuationValue CPSEnv.nil) (.nat argumentValue)
            1 [] (by simp) (.nat argumentValue)
            (.skip FEnv.nil CPSEnv.nil 2 continuationValue [] (by simp)
              (.nil CPSEnv.nil))
        have bodyNamesBelow : CPSNamesBelow bodyEnv 3 := by
          exact .bind 1 (.nat argumentValue)
            (.bind 2 continuationValue CPSEnv.nil) 3 (by omega)
            (.bind 2 continuationValue CPSEnv.nil 3 (by omega) (.nil 3))
        have bodyVarsBelow : varsBelow [1] 3 := by
          intro name member
          simp only [List.mem_singleton] at member
          omega
        have bodyContext :
            CPSAtomContextHolds bodyEnv [(.var 2, continuationValue)] := by
          intro contextAtom contextValue member
          simp only [List.mem_singleton] at member
          cases member
          simp [bodyEnv, cpsAtomValue, cpsLookup]
        have bodyContinuationCorrect :
            CPSContinuationCorrect
              (.cons (.nat argumentValue) FEnv.nil) [1]
              [(.var 2, continuationValue)]
              (fun value _ => .jump (.var 2) value)
              (.nat result) (.nat result) := by
          intro bodyTargetEnv bodySupply bodyAtom bodyTargetValue
            bodyRelated' bodyNamesBelow' bodyVarsBelow' bodyContext'
            bodyAtomEval bodyValueRel
          cases bodyValueRel with
          | nat =>
              have kontEval := bodyContext' (.var 2) continuationValue
                (by simp)
              have continuationBodyEval :
                  CPSBigEval
                    (.bind (supply + 1) (.nat result) env)
                    continuationBody (.nat result) := by
                exact .jumpHalt
                  (.bind (supply + 1) (.nat result) env)
                  .halt (.var (supply + 1)) (.nat result) rfl (by
                    simp [cpsAtomValue, cpsLookup])
              exact ⟨.nat result,
                .jumpContinuation bodyTargetEnv (.var 2) bodyAtom
                  (supply + 1) continuationBody env
                  (.nat result) (.nat result) kontEval bodyAtomEval
                  continuationBodyEval,
                .nat result⟩
        obtain ⟨bodyTargetValue, bodyTargetEval, bodyValueRel⟩ :=
          cpsCompile_numericForm_preservation bodyForm bodyEval bodyRelated
            bodyNamesBelow bodyVarsBelow
            [(.var 2, continuationValue)] bodyContext
            (fun value _ => .jump (.var 2) value)
            bodyContinuationCorrect
        have bodyTargetNat : bodyTargetValue = .nat result := by
          cases bodyValueRel
          rfl
        subst bodyTargetValue
        have continuationEval :
            CPSBigEval env
              (.letCont supply (supply + 1) continuationBody
                (.apply (.var 0) atom (.var supply)))
              (.nat result) := by
          exact .letCont env supply (supply + 1) continuationBody
            (.apply (.var 0) atom (.var supply)) (.nat result)
            (.applyClosure extendedEnv (.var 0) atom (.var supply)
              1 2 functionBody CPSEnv.nil (.nat argumentValue)
              continuationValue (.nat result) functionEval argumentAtomEval
              (by simp [cpsAtomValue, cpsLookup, extendedEnv,
                continuationValue])
              bodyTargetEval)
        exact ⟨.nat result, continuationEval, .nat result⟩
  obtain ⟨targetValue, argumentTargetEval, targetValueRel⟩ :=
    cpsCompile_numericForm_preservation argumentForm argumentEval
      argumentRelated argumentNamesBelow
      (by intro name member; simp at member)
      [(.var 0, functionValue)] argumentContext argumentContinuation
      argumentContinuationCorrect
  have targetValueEq : targetValue = .nat result := by
    cases targetValueRel
    rfl
  subst targetValue
  have targetEval :
      CPSBigEval CPSEnv.nil
        (cpsTransform (.app (.lam body) argument)) (.nat result) := by
    change CPSBigEval CPSEnv.nil
      (.letFun 0 1 2 functionBody
        (cpsCompile argument [] 3 argumentContinuation))
      (.nat result)
    exact .letFun CPSEnv.nil 0 1 2 functionBody
      (cpsCompile argument [] 3 argumentContinuation) (.nat result)
      argumentTargetEval
  have sourceEval :
      FEval FEnv.nil (.app (.lam body) argument) (.nat result) :=
    .appClosure FEnv.nil (.lam body) argument body FEnv.nil
      (.nat argumentValue) (.nat result)
      (.lam FEnv.nil body) argumentEval bodyEval
  exact ⟨sourceEval, targetEval, .nat result⟩

theorem cpsLambdaApplicationFreeApplication_preserves
    (argumentValue result : FValue) (argument body : FExpr)
    (argumentForm : CPSApplicationFreeForm argument)
    (bodyForm : CPSApplicationFreeForm body)
    (argumentEval : FEval FEnv.nil argument argumentValue)
    (bodyEval : FEval (.cons argumentValue FEnv.nil) body result) :
    FEval FEnv.nil (.app (.lam body) argument) result ∧
    ∃ targetValue,
      CPSBigEval CPSEnv.nil
        (cpsTransform (.app (.lam body) argument)) targetValue ∧
      CPSValueRel result targetValue := by
  let functionBody :=
    cpsCompile body [1] 3 (fun value _ => .jump (.var 2) value)
  let functionValue := CPSValue.closure 1 2 functionBody CPSEnv.nil
  let argumentEnv := CPSEnv.bind 0 functionValue CPSEnv.nil
  let argumentContinuation : CPSAtom → Nat → CPSExpr :=
    fun atom supply =>
      .letCont supply (supply + 1)
        (.jump .halt (.var (supply + 1)))
        (.apply (.var 0) atom (.var supply))
  have argumentRelated :
      FEnvCPSRel FEnv.nil argumentEnv [] :=
    .skip FEnv.nil CPSEnv.nil 0 functionValue [] (by simp)
      (.nil CPSEnv.nil)
  have argumentNamesBelow : CPSNamesBelow argumentEnv 3 :=
    .bind 0 functionValue CPSEnv.nil 3 (by omega) (.nil 3)
  have argumentContext :
      CPSAtomContextHolds argumentEnv [(.var 0, functionValue)] := by
    intro atom value member
    simp only [List.mem_singleton] at member
    cases member
    simp [argumentEnv, cpsAtomValue, cpsLookup]
  have argumentContinuationCorrect :
      CPSContinuationCorrect FEnv.nil []
        [(.var 0, functionValue)] argumentContinuation argumentValue result := by
    intro env supply atom targetArgument related envNamesBelow namesBelow
      contextHolds atomEval argumentRel
    let continuationBody :=
      CPSExpr.jump .halt (.var (supply + 1))
    let continuationValue :=
      CPSValue.continuation (supply + 1) continuationBody env
    let extendedEnv := CPSEnv.bind supply continuationValue env
    let bodyEnv :=
      CPSEnv.bind 1 targetArgument
        (.bind 2 continuationValue CPSEnv.nil)
    have functionEval :
        cpsAtomValue extendedEnv (.var 0) = some functionValue := by
      have stable := cpsAtomContextHolds_bind env
        [(.var 0, functionValue)] supply continuationValue envNamesBelow
        (by
          intro contextAtom contextValue member
          simp only [List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at member
          rcases member with ⟨rfl, rfl⟩
          exact contextHolds (.var 0) functionValue
            (by simp [functionValue, functionBody]))
      exact stable (.var 0) functionValue (by simp)
    have argumentAtomEval :
        cpsAtomValue extendedEnv atom = some targetArgument := by
      have stable :
          cpsAtomValue extendedEnv atom = cpsAtomValue env atom := by
        apply cpsAtomValue_bind_neq
        intro name atomEq
        subst atom
        have nameBelow := cpsLookup_nameBelow envNamesBelow atomEval
        omega
      rw [stable]
      exact atomEval
    have bodyRelated :
        FEnvCPSRel (.cons argumentValue FEnv.nil) bodyEnv [1] := by
      exact .cons argumentValue FEnv.nil
        (.bind 2 continuationValue CPSEnv.nil) targetArgument 1 []
        (by simp) argumentRel
        (.skip FEnv.nil CPSEnv.nil 2 continuationValue [] (by simp)
          (.nil CPSEnv.nil))
    have bodyNamesBelow : CPSNamesBelow bodyEnv 3 := by
      exact .bind 1 targetArgument
        (.bind 2 continuationValue CPSEnv.nil) 3 (by omega)
        (.bind 2 continuationValue CPSEnv.nil 3 (by omega) (.nil 3))
    have bodyVarsBelow : varsBelow [1] 3 := by
      intro name member
      simp only [List.mem_singleton] at member
      omega
    have bodyContext :
        CPSAtomContextHolds bodyEnv [(.var 2, continuationValue)] := by
      intro contextAtom contextValue member
      simp only [List.mem_singleton] at member
      cases member
      simp [bodyEnv, cpsAtomValue, cpsLookup]
    have bodyContinuationCorrect :
        CPSContinuationCorrect (.cons argumentValue FEnv.nil) [1]
          [(.var 2, continuationValue)]
          (fun value _ => .jump (.var 2) value) result result := by
      intro bodyTargetEnv bodySupply bodyAtom bodyTargetValue
        bodyRelated' bodyNamesBelow' bodyVarsBelow' bodyContext'
        bodyAtomEval bodyValueRel
      have kontEval := bodyContext' (.var 2) continuationValue (by simp)
      have continuationBodyEval :
          CPSBigEval (.bind (supply + 1) bodyTargetValue env)
            continuationBody bodyTargetValue := by
        simpa [continuationBody] using
          (CPSBigEval.jumpHalt
            (.bind (supply + 1) bodyTargetValue env)
            .halt (.var (supply + 1)) bodyTargetValue rfl (by
              simp [cpsAtomValue, cpsLookup]))
      exact ⟨bodyTargetValue,
        .jumpContinuation bodyTargetEnv (.var 2) bodyAtom (supply + 1)
          continuationBody env bodyTargetValue bodyTargetValue
          (by simpa [continuationValue, continuationBody] using kontEval)
          bodyAtomEval continuationBodyEval,
        bodyValueRel⟩
    obtain ⟨bodyTargetValue, bodyTargetEval, bodyValueRel⟩ :=
      cpsCompile_applicationFreeForm_preservation bodyForm bodyEval bodyRelated
        bodyNamesBelow bodyVarsBelow [(.var 2, continuationValue)]
        bodyContext (fun value _ => .jump (.var 2) value)
        bodyContinuationCorrect
    have continuationEval :
        CPSBigEval env
          (.letCont supply (supply + 1) continuationBody
            (.apply (.var 0) atom (.var supply)))
          bodyTargetValue := by
      exact .letCont env supply (supply + 1) continuationBody
        (.apply (.var 0) atom (.var supply)) bodyTargetValue
        (.applyClosure extendedEnv (.var 0) atom (.var supply)
          1 2 functionBody CPSEnv.nil targetArgument continuationValue
          bodyTargetValue functionEval argumentAtomEval
          (by simp [cpsAtomValue, cpsLookup, extendedEnv,
            continuationValue])
          (by
            simpa [bodyEnv, continuationValue, continuationBody] using
              bodyTargetEval))
    exact ⟨bodyTargetValue, continuationEval, bodyValueRel⟩
  obtain ⟨targetValue, argumentTargetEval, targetValueRel⟩ :=
    cpsCompile_applicationFreeForm_preservation argumentForm argumentEval
      argumentRelated argumentNamesBelow
      (by intro name member; simp at member)
      [(.var 0, functionValue)] argumentContext argumentContinuation
      argumentContinuationCorrect
  have targetEval :
      CPSBigEval CPSEnv.nil
        (cpsTransform (.app (.lam body) argument)) targetValue := by
    change CPSBigEval CPSEnv.nil
      (.letFun 0 1 2 functionBody
        (cpsCompile argument [] 3 argumentContinuation))
      targetValue
    exact .letFun CPSEnv.nil 0 1 2 functionBody
      (cpsCompile argument [] 3 argumentContinuation) targetValue
      argumentTargetEval
  have sourceEval :
      FEval FEnv.nil (.app (.lam body) argument) result :=
    .appClosure FEnv.nil (.lam body) argument body FEnv.nil
      argumentValue result (.lam FEnv.nil body) argumentEval bodyEval
  exact ⟨sourceEval, ⟨targetValue, targetEval, targetValueRel⟩⟩

theorem cpsRecursiveLiteralApplication_preserves
      (argument : Nat) (result : FValue) (body : FExpr)
      (form : CPSApplicationFreeForm body)
      (bodyEval :
        FEval
          (.cons (.nat argument)
            (.cons (.recClosure body FEnv.nil) FEnv.nil))
          body result) :
      FEval FEnv.nil
        (.letRec body (.app (.var 0) (.int argument))) result ∧
      (∃ targetValue, CPSBigEval CPSEnv.nil
        (cpsTransform (.letRec body (.app (.var 0) (.int argument))))
        targetValue ∧
        CPSValueRel result targetValue) := by
  let functionBody :=
      cpsCompile body [1, 0] 3 (fun value _ => .jump (.var 2) value)
  let recursiveValue :=
      CPSValue.recClosure 0 1 2 functionBody CPSEnv.nil
  let continuationBody := CPSExpr.jump .halt (.var 4)
  let continuationEnv := CPSEnv.bind 0 recursiveValue CPSEnv.nil
  let continuationValue :=
      CPSValue.continuation 4 continuationBody continuationEnv
  let bodyEnv :=
      CPSEnv.bind 1 (.nat argument)
        (.bind 0 recursiveValue (.bind 2 continuationValue CPSEnv.nil))
  let sourceBodyEnv :=
      FEnv.cons (.nat argument)
        (.cons (.recClosure body FEnv.nil) FEnv.nil)
  have bodyEnvironmentRelated : FEnvCPSRel sourceBodyEnv bodyEnv [1, 0] := by
      exact FEnvCPSRel.cons (.nat argument)
        (.cons (.recClosure body FEnv.nil) FEnv.nil)
        (.bind 0 recursiveValue (.bind 2 continuationValue CPSEnv.nil))
        (.nat argument) 1 [0] (by simp) (.nat argument)
        (FEnvCPSRel.cons (.recClosure body FEnv.nil) FEnv.nil
          (.bind 2 continuationValue CPSEnv.nil) recursiveValue 0 []
          (by simp)
          (cps_recClosure_value_rel (.nil CPSEnv.nil) body 0
            (.nil 0) (by intro name member; simp at member))
          (.skip FEnv.nil CPSEnv.nil 2 continuationValue [] (by simp)
            (.nil CPSEnv.nil)))
  have bodyNamesBelow : CPSNamesBelow bodyEnv 3 := by
      exact .bind 1 (.nat argument)
        (.bind 0 recursiveValue (.bind 2 continuationValue CPSEnv.nil))
        3 (by omega)
        (.bind 0 recursiveValue (.bind 2 continuationValue CPSEnv.nil)
          3 (by omega)
          (.bind 2 continuationValue CPSEnv.nil 3 (by omega) (.nil 3)))
  have bodyVarsBelow : varsBelow [1, 0] 3 := by
    intro name member
    simp only [List.mem_cons] at member
    rcases member with equal | equal
    · subst name
      omega
    · rcases equal with equal | equal
      · subst name
        omega
      · simp at equal
  have bodyContextHolds :
        CPSAtomContextHolds bodyEnv [(.var 2, continuationValue)] := by
      intro atom value member
      simp only [List.mem_singleton] at member
      cases member
      simp [bodyEnv, cpsAtomValue, cpsLookup]
  have continuationCorrect :
        CPSContinuationCorrect sourceBodyEnv [1, 0]
            [(.var 2, continuationValue)]
            (fun value _ => .jump (.var 2) value)
            result result := by
        intro env supply atom targetValue related envNamesBelow namesBelow
          contextHolds atomEval valueRel
        have kontEval :
            cpsAtomValue env (.var 2) = some continuationValue :=
          contextHolds (.var 2) continuationValue (by simp)
        have continuationBodyEval :
            CPSBigEval (.bind 4 targetValue continuationEnv)
              continuationBody targetValue := by
          exact .jumpHalt
            (.bind 4 targetValue continuationEnv)
            .halt (.var 4) targetValue rfl (by
              simp [cpsAtomValue, cpsLookup])
        refine ⟨targetValue, ?_, valueRel⟩
        exact .jumpContinuation env (.var 2) atom 4 continuationBody
          continuationEnv targetValue targetValue kontEval atomEval
          continuationBodyEval
  obtain ⟨targetBodyValue, targetBodyEval, targetBodyRel⟩ :=
        cpsCompile_applicationFreeForm_preservation form bodyEval bodyEnvironmentRelated
          bodyNamesBelow bodyVarsBelow [(.var 2, continuationValue)]
          bodyContextHolds (fun value _ => .jump (.var 2) value)
          continuationCorrect
  let targetCallEnv :=
        CPSEnv.bind 3 continuationValue
          (.bind 0 recursiveValue CPSEnv.nil)
  have targetEval :
        CPSBigEval CPSEnv.nil
          (cpsTransform (.letRec body (.app (.var 0) (.int argument))))
          targetBodyValue := by
      change CPSBigEval CPSEnv.nil
        (.letRecFun 0 1 2 functionBody
          (.letCont 3 4 continuationBody
            (.apply (.var 0) (.int argument) (.var 3))))
        targetBodyValue
      apply CPSBigEval.letRecFun
      apply CPSBigEval.letCont
      exact .applyRecClosure targetCallEnv (.var 0) (.int argument) (.var 3)
        0 1 2 functionBody CPSEnv.nil (.nat argument) continuationValue
        targetBodyValue
        (by simp [targetCallEnv, cpsAtomValue, cpsLookup, recursiveValue])
        (by simp [cpsAtomValue])
        (by simp [targetCallEnv, cpsAtomValue, cpsLookup])
        (by simpa [bodyEnv, continuationValue, continuationEnv,
          recursiveValue] using targetBodyEval)
  let recursiveSourceValue := FValue.recClosure body FEnv.nil
  let recursiveSourceEnv := FEnv.cons recursiveSourceValue FEnv.nil
  have sourceEval :
        FEval FEnv.nil
        (.letRec body (.app (.var 0) (.int argument))) result := by
    exact .letRec FEnv.nil body (.app (.var 0) (.int argument)) result
        (.appRecClosure recursiveSourceEnv (.var 0) (.int argument) body
          FEnv.nil (.nat argument) result
          (.var recursiveSourceEnv 0 recursiveSourceValue rfl)
          (.int recursiveSourceEnv argument)
          (by simpa [sourceBodyEnv, recursiveSourceValue] using bodyEval))
  exact ⟨sourceEval, ⟨targetBodyValue, targetEval, targetBodyRel⟩⟩

theorem cpsRecursiveApplicationFreeArgument_preserves
    (argumentValue result : FValue) (argument body : FExpr)
    (argumentForm : CPSApplicationFreeForm argument)
    (bodyForm : CPSApplicationFreeForm body)
    (argumentEval :
      FEval (.cons (.recClosure body FEnv.nil) FEnv.nil)
        argument argumentValue)
    (bodyEval :
      FEval
        (.cons argumentValue
          (.cons (.recClosure body FEnv.nil) FEnv.nil))
        body result) :
    FEval FEnv.nil (.letRec body (.app (.var 0) argument))
      result ∧
    (∃ targetValue, CPSBigEval CPSEnv.nil
      (cpsTransform (.letRec body (.app (.var 0) argument)))
      targetValue ∧
      CPSValueRel result targetValue) := by
  let functionBody :=
    cpsCompile body [1, 0] 3
      (fun value _ => .jump (.var 2) value)
  let recursiveValue :=
    CPSValue.recClosure 0 1 2 functionBody CPSEnv.nil
  let argumentEnv := CPSEnv.bind 0 recursiveValue CPSEnv.nil
  let argumentContinuation : CPSAtom → Nat → CPSExpr :=
    fun atom supply =>
      .letCont supply (supply + 1)
        (.jump .halt (.var (supply + 1)))
        (.apply (.var 0) atom (.var supply))
  let recursiveSourceValue := FValue.recClosure body FEnv.nil
  let recursiveSourceEnv := FEnv.cons recursiveSourceValue FEnv.nil
  have argumentRelated :
      FEnvCPSRel recursiveSourceEnv argumentEnv [0] := by
    exact .cons recursiveSourceValue FEnv.nil CPSEnv.nil recursiveValue 0 []
      (by simp)
      (cps_recClosure_value_rel (.nil CPSEnv.nil) body 0
        (.nil 0) (by intro name member; simp at member))
      (.nil CPSEnv.nil)
  have argumentNamesBelow : CPSNamesBelow argumentEnv 3 :=
    .bind 0 recursiveValue CPSEnv.nil 3 (by omega) (.nil 3)
  have argumentContext :
      CPSAtomContextHolds argumentEnv [(.var 0, recursiveValue)] := by
    intro atom value member
    simp only [List.mem_singleton] at member
    cases member
    simp [argumentEnv, cpsAtomValue, cpsLookup]
  have argumentContinuationCorrect :
      CPSContinuationCorrect recursiveSourceEnv [0]
        [(.var 0, recursiveValue)] argumentContinuation
        argumentValue result := by
    intro env supply atom targetArgument related envNamesBelow namesBelow
      contextHolds atomEval valueRel
    let continuationBody :=
      CPSExpr.jump .halt (.var (supply + 1))
    let continuationValue :=
      CPSValue.continuation (supply + 1) continuationBody env
    let extendedEnv := CPSEnv.bind supply continuationValue env
    let bodyEnv :=
      CPSEnv.bind 1 targetArgument
        (.bind 0 recursiveValue
          (.bind 2 continuationValue CPSEnv.nil))
    have functionEval :
        cpsAtomValue extendedEnv (.var 0) = some recursiveValue := by
      have stable := cpsAtomContextHolds_bind env
        [(.var 0, recursiveValue)] supply continuationValue envNamesBelow
        (by
          intro contextAtom contextValue member
          simp only [List.mem_cons, List.not_mem_nil, or_false,
            Prod.mk.injEq] at member
          rcases member with ⟨rfl, rfl⟩
          exact contextHolds (.var 0) recursiveValue (by simp))
      exact stable (.var 0) recursiveValue (by simp)
    have argumentAtomEval :
        cpsAtomValue extendedEnv atom = some targetArgument := by
      have stable :
          cpsAtomValue extendedEnv atom = cpsAtomValue env atom := by
        apply cpsAtomValue_bind_neq
        intro name atomEq
        subst atom
        have nameBelow := cpsLookup_nameBelow envNamesBelow atomEval
        omega
      rw [stable]
      exact atomEval
    have bodyRelated :
        FEnvCPSRel (.cons argumentValue recursiveSourceEnv)
          bodyEnv [1, 0] := by
      exact .cons argumentValue recursiveSourceEnv
        (.bind 0 recursiveValue (.bind 2 continuationValue CPSEnv.nil))
        targetArgument 1 [0] (by simp) valueRel
        (.cons recursiveSourceValue FEnv.nil
          (.bind 2 continuationValue CPSEnv.nil) recursiveValue 0 []
          (by simp)
          (cps_recClosure_value_rel (.nil CPSEnv.nil) body 0
            (.nil 0) (by intro name member; simp at member))
          (.skip FEnv.nil CPSEnv.nil 2 continuationValue [] (by simp)
            (.nil CPSEnv.nil)))
    have bodyNamesBelow : CPSNamesBelow bodyEnv 3 := by
      exact CPSNamesBelow.bind 1 targetArgument
        (.bind 0 recursiveValue (.bind 2 continuationValue CPSEnv.nil))
        3 (by omega)
        (CPSNamesBelow.bind 0 recursiveValue
          (.bind 2 continuationValue CPSEnv.nil) 3 (by omega)
          (CPSNamesBelow.bind 2 continuationValue CPSEnv.nil
            3 (by omega) (.nil 3)))
    have bodyVarsBelow : varsBelow [1, 0] 3 := by
      intro name member
      simp only [List.mem_cons] at member
      rcases member with equal | equal
      · subst name
        omega
      · rcases equal with equal | equal
        · subst name
          omega
        · simp at equal
    have bodyContext :
        CPSAtomContextHolds bodyEnv [(.var 2, continuationValue)] := by
      intro contextAtom contextValue member
      simp only [List.mem_singleton] at member
      cases member
      simp [bodyEnv, cpsAtomValue, cpsLookup]
    have bodyContinuationCorrect :
        CPSContinuationCorrect (.cons argumentValue recursiveSourceEnv)
          [1, 0] [(.var 2, continuationValue)]
          (fun value _ => .jump (.var 2) value) result result := by
      intro bodyTargetEnv bodySupply bodyAtom bodyTargetValue
        bodyRelated' bodyNamesBelow' bodyVarsBelow' bodyContext'
        bodyAtomEval bodyValueRel
      have kontEval := bodyContext' (.var 2) continuationValue (by simp)
      have continuationBodyEval :
          CPSBigEval (.bind (supply + 1) bodyTargetValue env)
            continuationBody bodyTargetValue := by
        simpa [continuationBody] using
          (CPSBigEval.jumpHalt
            (.bind (supply + 1) bodyTargetValue env)
            .halt (.var (supply + 1)) bodyTargetValue rfl (by
              simp [cpsAtomValue, cpsLookup]))
      exact ⟨bodyTargetValue,
        .jumpContinuation bodyTargetEnv (.var 2) bodyAtom (supply + 1)
          continuationBody env bodyTargetValue bodyTargetValue
          (by simpa [continuationValue, continuationBody] using kontEval)
          bodyAtomEval continuationBodyEval,
        bodyValueRel⟩
    obtain ⟨bodyTargetValue, bodyTargetEval, bodyValueRel⟩ :=
      cpsCompile_applicationFreeForm_preservation bodyForm bodyEval bodyRelated
        bodyNamesBelow bodyVarsBelow [(.var 2, continuationValue)] bodyContext
        (fun value _ => .jump (.var 2) value) bodyContinuationCorrect
    have continuationEval :
        CPSBigEval env
          (.letCont supply (supply + 1) continuationBody
            (.apply (.var 0) atom (.var supply)))
          bodyTargetValue := by
      exact .letCont env supply (supply + 1) continuationBody
        (.apply (.var 0) atom (.var supply)) bodyTargetValue
        (.applyRecClosure extendedEnv (.var 0) atom (.var supply)
          0 1 2 functionBody CPSEnv.nil targetArgument continuationValue
          bodyTargetValue functionEval argumentAtomEval
          (by simp [cpsAtomValue, cpsLookup, extendedEnv, continuationValue])
          (by
            simpa [bodyEnv, continuationValue, continuationBody] using
              bodyTargetEval))
    exact ⟨bodyTargetValue, continuationEval, bodyValueRel⟩
  obtain ⟨targetValue, argumentTargetEval, targetValueRel⟩ :=
    cpsCompile_applicationFreeForm_preservation argumentForm argumentEval
      argumentRelated argumentNamesBelow
      (by
        intro name member
        simp only [List.mem_singleton] at member
        subst name
        omega)
      [(.var 0, recursiveValue)] argumentContext argumentContinuation
      argumentContinuationCorrect
  have targetEval :
      CPSBigEval CPSEnv.nil
        (cpsTransform (.letRec body (.app (.var 0) argument)))
        targetValue := by
    change CPSBigEval CPSEnv.nil
      (.letRecFun 0 1 2 functionBody
        (cpsCompile argument [0] 3 argumentContinuation))
      targetValue
    exact .letRecFun CPSEnv.nil 0 1 2 functionBody
      (cpsCompile argument [0] 3 argumentContinuation) targetValue
      argumentTargetEval
  have sourceEval :
      FEval FEnv.nil (.letRec body (.app (.var 0) argument))
        result := by
    exact .letRec FEnv.nil body (.app (.var 0) argument) result
      (.appRecClosure recursiveSourceEnv (.var 0) argument body FEnv.nil
        argumentValue result
        (.var recursiveSourceEnv 0 recursiveSourceValue rfl)
        argumentEval bodyEval)
  exact ⟨sourceEval, ⟨targetValue, targetEval, targetValueRel⟩⟩

theorem cpsCompile_add_valueForm_preservation
    (leftForm : CPSValueForm left) (rightForm : CPSValueForm right)
    (leftEval : FEval sourceEnv left (.nat leftValue))
    (rightEval : FEval sourceEnv right (.nat rightValue))
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply)
    (context : List (CPSAtom × CPSValue))
    (contextHolds : CPSAtomContextHolds targetEnv context)
    (continuation : CPSAtom → Nat → CPSExpr)
    (continuationCorrect :
      CPSContinuationCorrect sourceEnv vars context continuation
        (.nat (leftValue + rightValue)) outputValue) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile (.add left right) vars supply continuation) targetValue ∧
      CPSValueRel outputValue targetValue := by
  have leftContinuationCorrect :
      CPSContinuationCorrect sourceEnv vars context
        (fun leftAtom nextSupply =>
          cpsCompile right vars nextSupply
            (fun rightAtom finalSupply =>
              .letAdd finalSupply leftAtom rightAtom
                (continuation (.var finalSupply) (finalSupply + 1))))
        (.nat leftValue) outputValue := by
    intro env currentSupply leftAtom targetLeft related'
      envNamesBelow' namesBelow' contextHolds' leftEval' leftRel
    cases leftRel with
    | nat =>
        have extendedContextHolds :
            CPSAtomContextHolds env
              ((leftAtom, .nat leftValue) :: context) := by
          intro atom value member
          simp only [List.mem_cons] at member
          rcases member with equal | member
          · cases equal
            exact leftEval'
          · exact contextHolds' atom value member
        have finalContinuationCorrect :
            CPSContinuationCorrect sourceEnv vars
              ((leftAtom, .nat leftValue) :: context)
              (fun rightAtom finalSupply =>
                .letAdd finalSupply leftAtom rightAtom
                  (continuation (.var finalSupply) (finalSupply + 1)))
              (.nat rightValue) outputValue := by
          simpa [CPSContinuationCorrect] using
            (cpsContinuationCorrect_letAdd sourceEnv vars context leftAtom
              leftValue rightValue continuation outputValue continuationCorrect)
        obtain ⟨result, resultEval, resultRel⟩ :=
          cpsCompile_valueForm_preservation rightForm rightEval related'
            envNamesBelow' namesBelow'
            ((leftAtom, .nat leftValue) :: context)
            extendedContextHolds
            (fun rightAtom finalSupply =>
              .letAdd finalSupply leftAtom rightAtom
                (continuation (.var finalSupply) (finalSupply + 1)))
            finalContinuationCorrect
        exact ⟨result, by simpa [cpsCompile] using resultEval, resultRel⟩
  obtain ⟨targetValue, evaluation, valueRel⟩ :=
    cpsCompile_valueForm_preservation leftForm leftEval related
      envNamesBelow namesBelow context contextHolds
      (fun leftAtom nextSupply => cpsGuard leftAtom (
        cpsCompile right vars nextSupply
          (fun rightAtom finalSupply =>
            .letAdd finalSupply leftAtom rightAtom
              (continuation (.var finalSupply) (finalSupply + 1)))))
      (cpsContinuationCorrect_guard leftContinuationCorrect)
  exact ⟨targetValue, by simpa [cpsCompile] using evaluation, valueRel⟩

theorem cpsCompile_lambda_bigEval (env : CPSEnv) (vars : List Nat)
    (supply : Nat) (body : FExpr) :
    CPSBigEval env
      (cpsCompile (.lam body) vars supply
        (fun atom _ => .jump .halt atom))
      (.closure (supply + 1) (supply + 2)
        (cpsCompile body ((supply + 1) :: vars) (supply + 3)
          (fun value _ => .jump (.var (supply + 2)) value))
        env) := by
  let functionBody :=
    cpsCompile body ((supply + 1) :: vars) (supply + 3)
      (fun value _ => .jump (.var (supply + 2)) value)
  have finalEval :
      CPSBigEval
        (.bind supply (.closure (supply + 1) (supply + 2) functionBody env)
          env)
        (.jump .halt (.var supply))
        (.closure (supply + 1) (supply + 2) functionBody env) :=
    .jumpHalt
      (.bind supply (.closure (supply + 1) (supply + 2) functionBody env)
        env)
      .halt (.var supply)
      (.closure (supply + 1) (supply + 2) functionBody env)
      rfl (by simp [cpsAtomValue, cpsLookup])
  change CPSBigEval env
    (.letFun supply (supply + 1) (supply + 2) functionBody
      (.jump .halt (.var supply)))
    (.closure (supply + 1) (supply + 2) functionBody env)
  exact .letFun env supply (supply + 1) (supply + 2) functionBody
    (.jump .halt (.var supply))
    (.closure (supply + 1) (supply + 2) functionBody env) finalEval

theorem cpsCompile_lambda_preserves
    (captured : FEnvCPSRel sourceEnv targetEnv vars)
    (supply : Nat) (body : FExpr)
    (envNamesBelow : CPSNamesBelow targetEnv supply)
    (namesBelow : varsBelow vars supply) :
    ∃ targetValue,
      CPSBigEval targetEnv
        (cpsCompile (.lam body) vars supply
          (fun atom _ => .jump .halt atom))
        targetValue ∧
      CPSValueRel (.closure body sourceEnv) targetValue := by
  let targetValue :=
    CPSValue.closure (supply + 1) (supply + 2)
      (cpsCompile body ((supply + 1) :: vars) (supply + 3)
        (fun value _ => .jump (.var (supply + 2)) value))
      targetEnv
  exact ⟨targetValue,
    cpsCompile_lambda_bigEval targetEnv vars supply body,
    cps_lambda_value_rel captured body supply envNamesBelow namesBelow⟩

theorem cpsTransform_int_preserves (value : Nat) :
    CPSBigEval CPSEnv.nil (cpsTransform (.int value)) (.nat value) := by
  simpa [cpsTransform] using
    cpsCompile_int_preserves CPSEnv.nil [] 0 value

theorem cpsTransform_lambda_preserves (body : FExpr) :
    ∃ targetValue,
      CPSBigEval CPSEnv.nil (cpsTransform (.lam body)) targetValue ∧
      CPSValueRel (.closure body FEnv.nil) targetValue := by
  refine ⟨.closure 1 2
    (cpsCompile body [1] 3 (fun value _ => .jump (.var 2) value))
    CPSEnv.nil, ?_, ?_⟩
  · simpa [cpsTransform] using
      cpsCompile_lambda_bigEval CPSEnv.nil [] 0 body
  · exact cps_lambda_compiles_to_related_closure body

theorem cpsBigEval_sound {env : CPSEnv} {expr : CPSExpr} {value : CPSValue}
    (evaluation : CPSBigEval env expr value) :
    ∃ fuel, evalCPS fuel env expr = some value := by
  induction evaluation with
  | jumpHalt env kont value result halted evaluated =>
        exact ⟨1, by simp [evalCPS, halted, evaluated]⟩
  | jumpContinuation env kont value parameter body captured result argument
        continuation evaluated bodyEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by simp [evalCPS, continuation, evaluated, runs]⟩
  | letVal env name atom body value result evaluated bodyEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by simp [evalCPS, evaluated, runs]⟩
  | letAdd env name left right body leftValue rightValue result
        leftEval rightEval bodyEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by simp [evalCPS, leftEval, rightEval, runs]⟩
  | branchZero env test yes no result testEval branchEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by simp [evalCPS, testEval, runs]⟩
  | branchNonzero env test yes no value result testEval branchEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by simp [evalCPS, testEval, runs]⟩
  | letFun env name argument kont functionBody next result nextEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by simp [evalCPS, runs]⟩
  | letRecFun env name argument kont functionBody next result nextEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by simp [evalCPS, runs]⟩
  | applyClosure env fn argument kont argName kontName body captured
        argValue kontValue result fnEval argEval kontEval bodyEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by
          simp [evalCPS, fnEval, argEval, kontEval, runs]⟩
  | applyRecClosure env fn argument kont fnName argName kontName body captured
        argValue kontValue result fnEval argEval kontEval bodyEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by
          simp [evalCPS, fnEval, argEval, kontEval, runs]⟩
  | letCont env name parameter continuation next result nextEval ih =>
        rcases ih with ⟨fuel, runs⟩
        exact ⟨fuel + 1, by simp [evalCPS, runs]⟩

theorem cpsTransform_terminates
   (evaluation : FEval FEnv.nil expr sourceValue) :
   ∃ fuel targetValue,
     evalCPS fuel CPSEnv.nil (cpsTransform expr) = some targetValue ∧
     CPSValueRel sourceValue targetValue := by
  obtain ⟨targetValue, targetEval, valueRel⟩ :=
   cpsTransform_eval_preservation evaluation
  obtain ⟨fuel, runs⟩ := cpsBigEval_sound targetEval
  exact ⟨fuel, targetValue, runs, valueRel⟩

theorem cpsNestedApplication_terminates :
    ∃ fuel targetValue,
      evalCPS fuel CPSEnv.nil (cpsTransform cpsNestedApplication) =
        some targetValue ∧
      CPSValueRel (.nat 7) targetValue :=
  cpsTransform_terminates cpsNestedApplication_source

theorem closedNestedRecursiveCalls_terminates :
    ∃ fuel targetValue,
      evalCPS fuel CPSEnv.nil
        (cpsTransform closedNestedRecursiveCalls) = some targetValue ∧
      CPSValueRel (.nat 23) targetValue :=
  cpsTransform_terminates closedNestedRecursiveCalls_source

theorem cpsTransform_applicationFreeForm_terminates
    (form : CPSApplicationFreeForm expr)
    (evaluation : FEval FEnv.nil expr sourceValue) :
    ∃ fuel targetValue,
      evalCPS fuel CPSEnv.nil (cpsTransform expr) = some targetValue ∧
      CPSValueRel sourceValue targetValue := by
  obtain ⟨targetValue, targetEval, valueRel⟩ :=
    cpsTransform_applicationFreeForm_preserves form evaluation
  obtain ⟨fuel, runs⟩ := cpsBigEval_sound targetEval
  exact ⟨fuel, targetValue, runs, valueRel⟩

theorem evalCPS_complete (fuel : Nat) (env : CPSEnv) (expr : CPSExpr)
    (value : CPSValue) (evaluation : evalCPS fuel env expr = some value) :
    CPSBigEval env expr value := by
  induction fuel generalizing env expr value with
  | zero =>
      simp [evalCPS] at evaluation
  | succ fuel ih =>
      cases expr with
      | jump kont atom =>
          cases hkont : cpsAtomValue env kont with
          | none => simp [evalCPS, hkont] at evaluation
          | some kontValue =>
              cases kontValue with
              | halt =>
                  cases hatom : cpsAtomValue env atom with
                  | none => simp [evalCPS, hkont, hatom] at evaluation
                  | some result =>
                      have resultEq : result = value := by
                        simpa [evalCPS, hkont, hatom] using evaluation
                      subst value
                      exact .jumpHalt env kont atom result hkont hatom
              | nat n => simp [evalCPS, hkont] at evaluation
              | closure argName kontName body captured =>
                  simp [evalCPS, hkont] at evaluation
              | recClosure fnName argName kontName body captured =>
                  simp [evalCPS, hkont] at evaluation
              | continuation parameter body captured =>
                  cases hatom : cpsAtomValue env atom with
                  | none => simp [evalCPS, hkont, hatom] at evaluation
                  | some argument =>
                      have bodyEvaluation :
                          evalCPS fuel (.bind parameter argument captured) body =
                            some value := by
                        simpa [evalCPS, hkont, hatom] using evaluation
                      exact .jumpContinuation env kont atom parameter body
                        captured value argument hkont hatom
                        (ih _ _ _ bodyEvaluation)
      | letVal name atom body =>
          cases hatom : cpsAtomValue env atom with
          | none => simp [evalCPS, hatom] at evaluation
          | some atomValue =>
              have bodyEvaluation :
                  evalCPS fuel (.bind name atomValue env) body = some value := by
                simpa [evalCPS, hatom] using evaluation
              exact .letVal env name atom body atomValue value hatom
                (ih _ _ _ bodyEvaluation)
      | letAdd name left right body =>
          cases hleft : cpsAtomValue env left with
          | none => simp [evalCPS, hleft] at evaluation
          | some leftValue =>
              cases leftValue with
              | nat leftNat =>
                  cases hright : cpsAtomValue env right with
                  | none => simp [evalCPS, hleft, hright] at evaluation
                  | some rightValue =>
                      cases rightValue with
                      | nat rightNat =>
                          have bodyEvaluation :
                              evalCPS fuel
                                (.bind name (.nat (leftNat + rightNat)) env)
                                body = some value := by
                            simpa [evalCPS, hleft, hright] using evaluation
                          exact .letAdd env name left right body leftNat
                            rightNat value hleft hright
                            (ih _ _ _ bodyEvaluation)
                      | closure argName kontName code captured =>
                          simp [evalCPS, hleft, hright] at evaluation
                      | recClosure fnName argName kontName code captured =>
                          simp [evalCPS, hleft, hright] at evaluation
                      | continuation parameter code captured =>
                          simp [evalCPS, hleft, hright] at evaluation
                      | halt => simp [evalCPS, hleft, hright] at evaluation
              | closure argName kontName code captured =>
                  simp [evalCPS, hleft] at evaluation
              | recClosure fnName argName kontName code captured =>
                  simp [evalCPS, hleft] at evaluation
              | continuation parameter code captured =>
                  simp [evalCPS, hleft] at evaluation
              | halt => simp [evalCPS, hleft] at evaluation
      | branchZero test yes no =>
          cases htest : cpsAtomValue env test with
          | none => simp [evalCPS, htest] at evaluation
          | some testValue =>
              cases testValue with
              | nat n =>
                  cases n with
                  | zero =>
                      have branchEvaluation :
                          evalCPS fuel env yes = some value := by
                        simpa [evalCPS, htest] using evaluation
                      exact .branchZero env test yes no value htest
                        (ih _ _ _ branchEvaluation)
                  | succ n =>
                      have branchEvaluation :
                          evalCPS fuel env no = some value := by
                        simpa [evalCPS, htest] using evaluation
                      exact .branchNonzero env test yes no n value htest
                        (ih _ _ _ branchEvaluation)
              | closure argName kontName code captured =>
                  simp [evalCPS, htest] at evaluation
              | recClosure fnName argName kontName code captured =>
                  simp [evalCPS, htest] at evaluation
              | continuation parameter code captured =>
                  simp [evalCPS, htest] at evaluation
              | halt => simp [evalCPS, htest] at evaluation
      | letFun name argument kont body next =>
          have nextEvaluation :
              evalCPS fuel
                (.bind name (.closure argument kont body env) env) next =
                some value := by
            simpa [evalCPS] using evaluation
          exact .letFun env name argument kont body next value
            (ih _ _ _ nextEvaluation)
      | letRecFun name argument kont body next =>
          have nextEvaluation :
              evalCPS fuel
                (.bind name (.recClosure name argument kont body env) env)
                next = some value := by
            simpa [evalCPS] using evaluation
          exact .letRecFun env name argument kont body next value
            (ih _ _ _ nextEvaluation)
      | apply fn atom kont =>
          cases hfn : cpsAtomValue env fn with
          | none => simp [evalCPS, hfn] at evaluation
          | some fnValue =>
              cases fnValue with
              | closure argName kontName body captured =>
                  cases hatom : cpsAtomValue env atom with
                  | none => simp [evalCPS, hfn, hatom] at evaluation
                  | some argument =>
                      cases hkont : cpsAtomValue env kont with
                      | none => simp [evalCPS, hfn, hatom, hkont] at evaluation
                      | some kontValue =>
                          have bodyEvaluation :
                              evalCPS fuel
                                (.bind argName argument
                                  (.bind kontName kontValue captured))
                                body = some value := by
                            simpa [evalCPS, hfn, hatom, hkont] using evaluation
                          exact .applyClosure env fn atom kont argName
                            kontName body captured argument kontValue value
                            hfn hatom hkont (ih _ _ _ bodyEvaluation)
              | recClosure fnName argName kontName body captured =>
                  cases hatom : cpsAtomValue env atom with
                  | none => simp [evalCPS, hfn, hatom] at evaluation
                  | some argument =>
                      cases hkont : cpsAtomValue env kont with
                      | none => simp [evalCPS, hfn, hatom, hkont] at evaluation
                      | some kontValue =>
                          have bodyEvaluation :
                              evalCPS fuel
                                (.bind argName argument
                                  (.bind fnName
                                    (.recClosure fnName argName kontName body
                                      captured)
                                    (.bind kontName kontValue captured)))
                                body = some value := by
                            simpa [evalCPS, hfn, hatom, hkont] using evaluation
                          exact .applyRecClosure env fn atom kont fnName
                            argName kontName body captured argument kontValue
                            value hfn hatom hkont (ih _ _ _ bodyEvaluation)
              | nat n => simp [evalCPS, hfn] at evaluation
              | continuation parameter code captured =>
                  simp [evalCPS, hfn] at evaluation
              | halt => simp [evalCPS, hfn] at evaluation
      | letCont name parameter continuation next =>
          have nextEvaluation :
              evalCPS fuel
                (.bind name (.continuation parameter continuation env) env)
                next = some value := by
            simpa [evalCPS] using evaluation
          exact .letCont env name parameter continuation next value
            (ih _ _ _ nextEvaluation)

theorem cps_identity_application_preservation (value : Nat) :
    FEval FEnv.nil
      (.app (.lam (.var 0)) (.int value))
      (.nat value) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform (.app (.lam (.var 0)) (.int value)))
      (.nat value) ∧
    CPSValueRel (.nat value) (.nat value) := by
  constructor
  · exact .appClosure FEnv.nil (.lam (.var 0)) (.int value) (.var 0)
      FEnv.nil (.nat value) (.nat value)
      (.lam FEnv.nil (.var 0))
      (.int FEnv.nil value)
      (.var (.cons (.nat value) FEnv.nil) 0 (.nat value) rfl)
  constructor
  · exact evalCPS_complete 100 CPSEnv.nil
      (cpsTransform (.app (.lam (.var 0)) (.int value)))
      (.nat value) (by rfl)
  · exact .nat value

theorem cps_recursive_identity_preservation (value : Nat) :
    FEval FEnv.nil
      (.letRec (.var 0) (.app (.var 0) (.int value)))
      (.nat value) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform
        (.letRec (.var 0) (.app (.var 0) (.int value))))
      (.nat value) ∧
    CPSValueRel (.nat value) (.nat value) := by
  constructor
  · let recursiveEnv : FEnv :=
      .cons (.recClosure (.var 0) FEnv.nil) FEnv.nil
    exact .letRec FEnv.nil (.var 0) (.app (.var 0) (.int value))
      (.nat value)
      (.appRecClosure recursiveEnv (.var 0) (.int value) (.var 0)
        FEnv.nil (.nat value) (.nat value)
        (.var recursiveEnv 0 (.recClosure (.var 0) FEnv.nil) rfl)
        (.int recursiveEnv value)
        (.var (.cons (.nat value) recursiveEnv) 0 (.nat value) rfl))
  constructor
  · exact evalCPS_complete 100 CPSEnv.nil
      (cpsTransform
        (.letRec (.var 0) (.app (.var 0) (.int value))))
      (.nat value) (by rfl)
  · exact .nat value

def cpsTerminatingRecursiveBody (constant : Nat) : FExpr :=
  .ifZero (.var 0) (.int constant)
    (.app (.var 1) (.int 0))

def cpsTerminatingRecursiveProgram (constant argument : Nat) : FExpr :=
  .letRec (cpsTerminatingRecursiveBody constant)
    (.app (.var 0) (.int argument))

theorem cpsTerminatingRecursiveBody_eval (constant argument : Nat) :
    FEval
      (.cons (.nat argument)
        (.cons (.recClosure (cpsTerminatingRecursiveBody constant) FEnv.nil)
          FEnv.nil))
      (cpsTerminatingRecursiveBody constant) (.nat constant) := by
  cases argument with
  | zero =>
      exact .ifZero
        (.cons (.nat 0)
          (.cons (.recClosure (cpsTerminatingRecursiveBody constant)
            FEnv.nil) FEnv.nil))
        (.var 0) (.int constant)
        (.app (.var 1) (.int 0)) (.nat constant)
        (.var _ 0 (.nat 0) rfl) (.int _ constant)
  | succ argument =>
      let recursiveValue :=
        FValue.recClosure (cpsTerminatingRecursiveBody constant) FEnv.nil
      let recursiveEnv := FEnv.cons (.nat (argument + 1))
        (.cons recursiveValue FEnv.nil)
      exact .ifNonzero recursiveEnv (.var 0) (.int constant)
        (.app (.var 1) (.int 0)) (argument + 1) (.nat constant)
        (.var recursiveEnv 0 (.nat (argument + 1)) rfl)
        (by omega)
        (.appRecClosure recursiveEnv (.var 1) (.int 0)
          (cpsTerminatingRecursiveBody constant) FEnv.nil
          (.nat 0) (.nat constant)
          (.var recursiveEnv 1 recursiveValue rfl)
          (.int recursiveEnv 0)
          (.ifZero
            (.cons (.nat 0) (.cons recursiveValue FEnv.nil))
            (.var 0) (.int constant) (.app (.var 1) (.int 0))
            (.nat constant)
            (.var _ 0 (.nat 0) rfl) (.int _ constant)))

theorem cpsTerminatingRecursiveProgram_source
    (constant argument : Nat) :
    FEval FEnv.nil (cpsTerminatingRecursiveProgram constant argument)
      (.nat constant) := by
  let recursiveValue :=
    FValue.recClosure (cpsTerminatingRecursiveBody constant) FEnv.nil
  let recursiveEnv := FEnv.cons recursiveValue FEnv.nil
  unfold cpsTerminatingRecursiveProgram
  exact .letRec FEnv.nil (cpsTerminatingRecursiveBody constant)
    (.app (.var 0) (.int argument)) (.nat constant)
    (.appRecClosure recursiveEnv (.var 0) (.int argument)
      (cpsTerminatingRecursiveBody constant) FEnv.nil
      (.nat argument) (.nat constant)
      (.var recursiveEnv 0 recursiveValue rfl)
      (.int recursiveEnv argument)
      (by
        simpa [recursiveEnv, recursiveValue] using
          cpsTerminatingRecursiveBody_eval constant argument))

theorem cpsTerminatingRecursiveProgram_target
    (constant argument : Nat) :
    CPSBigEval CPSEnv.nil
      (cpsTransform (cpsTerminatingRecursiveProgram constant argument))
      (.nat constant) := by
  obtain ⟨targetValue, targetEval, valueRel⟩ :=
    cpsTransform_eval_preservation
      (cpsTerminatingRecursiveProgram_source constant argument)
  cases valueRel
  exact targetEval

theorem cpsTerminatingRecursiveProgram_preserves
    (constant argument : Nat) :
    FEval FEnv.nil (cpsTerminatingRecursiveProgram constant argument)
      (.nat constant) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform (cpsTerminatingRecursiveProgram constant argument))
      (.nat constant) ∧
    CPSValueRel (.nat constant) (.nat constant) :=
  ⟨cpsTerminatingRecursiveProgram_source constant argument,
    cpsTerminatingRecursiveProgram_target constant argument,
    .nat constant⟩

theorem cpsTerminatingRecursiveProgram_terminates
    (constant argument : Nat) :
    ∃ fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform (cpsTerminatingRecursiveProgram constant argument)) =
          some (.nat constant) :=
  cpsBigEval_sound (cpsTerminatingRecursiveProgram_target constant argument)

theorem cps_constantFunction_application_source (argument constant : Nat) :
    FEval FEnv.nil
      (.app (.lam (.int constant)) (.int argument))
      (.nat constant) := by
  exact .appClosure FEnv.nil (.lam (.int constant)) (.int argument)
    (.int constant) FEnv.nil (.nat argument) (.nat constant)
    (.lam FEnv.nil (.int constant))
    (.int FEnv.nil argument)
    (.int (.cons (.nat argument) FEnv.nil) constant)

theorem cps_constantFunction_application_target (argument constant : Nat) :
    CPSBigEval CPSEnv.nil
      (cpsTransform (.app (.lam (.int constant)) (.int argument)))
      (.nat constant) := by
  exact evalCPS_complete 100 CPSEnv.nil
    (cpsTransform (.app (.lam (.int constant)) (.int argument)))
    (.nat constant) (by rfl)

theorem cps_constantFunction_application_preserves
    (argument constant : Nat) :
    FEval FEnv.nil
      (.app (.lam (.int constant)) (.int argument))
      (.nat constant) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform (.app (.lam (.int constant)) (.int argument)))
      (.nat constant) ∧
    CPSValueRel (.nat constant) (.nat constant) :=
  ⟨cps_constantFunction_application_source argument constant,
    cps_constantFunction_application_target argument constant, .nat constant⟩

theorem cps_arithmeticFunction_application_source
    (argument constant : Nat) :
    FEval FEnv.nil
      (.app (.lam (.add (.var 0) (.int constant))) (.int argument))
      (.nat (argument + constant)) := by
  exact .appClosure FEnv.nil
    (.lam (.add (.var 0) (.int constant))) (.int argument)
    (.add (.var 0) (.int constant)) FEnv.nil
    (.nat argument) (.nat (argument + constant))
    (.lam FEnv.nil (.add (.var 0) (.int constant)))
    (.int FEnv.nil argument)
    (.add (.cons (.nat argument) FEnv.nil)
      (.var 0) (.int constant) argument constant
      (.var _ 0 (.nat argument) rfl)
      (.int _ constant))

theorem cps_arithmeticFunction_application_target
    (argument constant : Nat) :
    CPSBigEval CPSEnv.nil
      (cpsTransform
        (.app (.lam (.add (.var 0) (.int constant))) (.int argument)))
      (.nat (argument + constant)) := by
  exact evalCPS_complete 120 CPSEnv.nil
    (cpsTransform
      (.app (.lam (.add (.var 0) (.int constant))) (.int argument)))
    (.nat (argument + constant)) (by cases argument <;> rfl)

theorem cps_arithmeticFunction_application_preserves
    (argument constant : Nat) :
    FEval FEnv.nil
      (.app (.lam (.add (.var 0) (.int constant))) (.int argument))
      (.nat (argument + constant)) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform
        (.app (.lam (.add (.var 0) (.int constant))) (.int argument)))
      (.nat (argument + constant)) ∧
    CPSValueRel (.nat (argument + constant))
      (.nat (argument + constant)) :=
  ⟨cps_arithmeticFunction_application_source argument constant,
    cps_arithmeticFunction_application_target argument constant,
    .nat (argument + constant)⟩

def cpsClosureCaptureApplication (captured argument : Nat) : FExpr :=
  .letE (.int captured)
    (.app (.lam (.var 1)) (.int argument))

theorem cpsClosureCaptureApplication_source
    (captured argument : Nat) :
    FEval FEnv.nil (cpsClosureCaptureApplication captured argument)
      (.nat captured) := by
  unfold cpsClosureCaptureApplication
  exact .letE FEnv.nil (.int captured)
    (.app (.lam (.var 1)) (.int argument))
    (.nat captured) (.nat captured)
    (.int FEnv.nil captured)
    (.appClosure (.cons (.nat captured) FEnv.nil)
      (.lam (.var 1)) (.int argument) (.var 1)
      (.cons (.nat captured) FEnv.nil)
      (.nat argument) (.nat captured)
      (.lam (.cons (.nat captured) FEnv.nil) (.var 1))
      (.int (.cons (.nat captured) FEnv.nil) argument)
      (.var
        (.cons (.nat argument) (.cons (.nat captured) FEnv.nil))
        1 (.nat captured) rfl))

theorem cpsClosureCaptureApplication_target
    (captured argument : Nat) :
    CPSBigEval CPSEnv.nil
      (cpsTransform (cpsClosureCaptureApplication captured argument))
      (.nat captured) := by
  exact evalCPS_complete 160 CPSEnv.nil
    (cpsTransform (cpsClosureCaptureApplication captured argument))
    (.nat captured) (by
      unfold cpsClosureCaptureApplication
      rfl)

theorem cpsClosureCaptureApplication_preserves
    (captured argument : Nat) :
    FEval FEnv.nil (cpsClosureCaptureApplication captured argument)
      (.nat captured) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform (cpsClosureCaptureApplication captured argument))
      (.nat captured) ∧
    CPSValueRel (.nat captured) (.nat captured) :=
  ⟨cpsClosureCaptureApplication_source captured argument,
    cpsClosureCaptureApplication_target captured argument, .nat captured⟩

def cpsCapturedArithmeticApplication (captured argument : Nat) : FExpr :=
  .letE (.int captured)
    (.app (.lam (.add (.var 0) (.var 1))) (.int argument))

theorem cpsCapturedArithmeticApplication_source
    (captured argument : Nat) :
    FEval FEnv.nil
      (cpsCapturedArithmeticApplication captured argument)
      (.nat (argument + captured)) := by
  unfold cpsCapturedArithmeticApplication
  exact .letE FEnv.nil (.int captured)
    (.app (.lam (.add (.var 0) (.var 1))) (.int argument))
    (.nat captured) (.nat (argument + captured))
    (.int FEnv.nil captured)
    (.appClosure (.cons (.nat captured) FEnv.nil)
      (.lam (.add (.var 0) (.var 1))) (.int argument)
      (.add (.var 0) (.var 1)) (.cons (.nat captured) FEnv.nil)
      (.nat argument) (.nat (argument + captured))
      (.lam (.cons (.nat captured) FEnv.nil)
        (.add (.var 0) (.var 1)))
      (.int (.cons (.nat captured) FEnv.nil) argument)
      (.add
        (.cons (.nat argument) (.cons (.nat captured) FEnv.nil))
        (.var 0) (.var 1) argument captured
        (.var _ 0 (.nat argument) rfl)
        (.var _ 1 (.nat captured) rfl)))

theorem cpsCapturedArithmeticApplication_target
    (captured argument : Nat) :
    CPSBigEval CPSEnv.nil
      (cpsTransform (cpsCapturedArithmeticApplication captured argument))
      (.nat (argument + captured)) := by
  exact evalCPS_complete 200 CPSEnv.nil
    (cpsTransform (cpsCapturedArithmeticApplication captured argument))
    (.nat (argument + captured)) (by
      unfold cpsCapturedArithmeticApplication
      cases argument <;> rfl)

theorem cpsCapturedArithmeticApplication_preserves
    (captured argument : Nat) :
    FEval FEnv.nil
      (cpsCapturedArithmeticApplication captured argument)
      (.nat (argument + captured)) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform (cpsCapturedArithmeticApplication captured argument))
      (.nat (argument + captured)) ∧
    CPSValueRel (.nat (argument + captured))
      (.nat (argument + captured)) :=
  ⟨cpsCapturedArithmeticApplication_source captured argument,
    cpsCapturedArithmeticApplication_target captured argument,
    .nat (argument + captured)⟩

def cpsTwoNonTailCalls (left right : Nat) : FExpr :=
  .add
    (.app (.lam (.var 0)) (.int left))
    (.app (.lam (.var 0)) (.int right))

theorem cpsTwoNonTailCalls_source (left right : Nat) :
    FEval FEnv.nil (cpsTwoNonTailCalls left right)
      (.nat (left + right)) := by
  unfold cpsTwoNonTailCalls
  exact .add FEnv.nil
    (.app (.lam (.var 0)) (.int left))
    (.app (.lam (.var 0)) (.int right))
    left right
    (.appClosure FEnv.nil (.lam (.var 0)) (.int left) (.var 0)
      FEnv.nil (.nat left) (.nat left)
      (.lam FEnv.nil (.var 0)) (.int FEnv.nil left)
      (.var (.cons (.nat left) FEnv.nil) 0 (.nat left) rfl))
    (.appClosure FEnv.nil (.lam (.var 0)) (.int right) (.var 0)
      FEnv.nil (.nat right) (.nat right)
      (.lam FEnv.nil (.var 0)) (.int FEnv.nil right)
      (.var (.cons (.nat right) FEnv.nil) 0 (.nat right) rfl))

theorem cpsTwoNonTailCalls_target (left right : Nat) :
    CPSBigEval CPSEnv.nil (cpsTransform (cpsTwoNonTailCalls left right))
      (.nat (left + right)) := by
  exact evalCPS_complete 240 CPSEnv.nil
    (cpsTransform (cpsTwoNonTailCalls left right))
    (.nat (left + right)) (by
      unfold cpsTwoNonTailCalls
      cases left <;> rfl)

theorem cpsTwoNonTailCalls_preserves (left right : Nat) :
    FEval FEnv.nil (cpsTwoNonTailCalls left right)
      (.nat (left + right)) ∧
    CPSBigEval CPSEnv.nil (cpsTransform (cpsTwoNonTailCalls left right))
      (.nat (left + right)) ∧
    CPSValueRel (.nat (left + right)) (.nat (left + right)) :=
  ⟨cpsTwoNonTailCalls_source left right,
    cpsTwoNonTailCalls_target left right, .nat (left + right)⟩

def cpsCapturedRecursiveApplication (captured argument : Nat) : FExpr :=
  .letE (.int captured)
    (.letRec (.var 0) (.app (.var 0) (.int argument)))

theorem cpsCapturedRecursiveApplication_source
    (captured argument : Nat) :
    FEval FEnv.nil
      (cpsCapturedRecursiveApplication captured argument)
      (.nat argument) := by
  let capturedEnv : FEnv := .cons (.nat captured) .nil
  let recursiveClosure : FValue := .recClosure (.var 0) capturedEnv
  let recursiveEnv : FEnv := .cons recursiveClosure capturedEnv
  unfold cpsCapturedRecursiveApplication
  exact .letE .nil (.int captured)
    (.letRec (.var 0) (.app (.var 0) (.int argument)))
    (.nat captured) (.nat argument)
    (.int .nil captured)
    (.letRec capturedEnv (.var 0) (.app (.var 0) (.int argument))
      (.nat argument)
      (.appRecClosure recursiveEnv (.var 0) (.int argument)
        (.var 0) capturedEnv (.nat argument) (.nat argument)
        (.var recursiveEnv 0 recursiveClosure rfl)
        (.int recursiveEnv argument)
        (.var
          (.cons (.nat argument) (.cons recursiveClosure capturedEnv))
          0 (.nat argument) rfl)))

theorem cpsCapturedRecursiveApplication_target
    (captured argument : Nat) :
    CPSBigEval CPSEnv.nil
      (cpsTransform (cpsCapturedRecursiveApplication captured argument))
      (.nat argument) := by
  exact evalCPS_complete 200 CPSEnv.nil
    (cpsTransform (cpsCapturedRecursiveApplication captured argument))
    (.nat argument) (by
      unfold cpsCapturedRecursiveApplication
      rfl)

theorem cpsCapturedRecursiveApplication_preserves
    (captured argument : Nat) :
    FEval FEnv.nil
      (cpsCapturedRecursiveApplication captured argument)
      (.nat argument) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform (cpsCapturedRecursiveApplication captured argument))
      (.nat argument) ∧
    CPSValueRel (.nat argument) (.nat argument) :=
  ⟨cpsCapturedRecursiveApplication_source captured argument,
    cpsCapturedRecursiveApplication_target captured argument, .nat argument⟩

theorem cps_constantFunction_application_terminates
    (argument constant : Nat) :
    ∃ fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform (.app (.lam (.int constant)) (.int argument))) =
        some (.nat constant) :=
  cpsBigEval_sound (cps_constantFunction_application_target argument constant)

theorem cps_arithmeticFunction_application_terminates
    (argument constant : Nat) :
    ∃ fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform
          (.app (.lam (.add (.var 0) (.int constant))) (.int argument))) =
        some (.nat (argument + constant)) :=
  cpsBigEval_sound (cps_arithmeticFunction_application_target argument constant)

theorem cpsCapturedArithmeticApplication_terminates
    (captured argument : Nat) :
    ∃ fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform (cpsCapturedArithmeticApplication captured argument)) =
        some (.nat (argument + captured)) :=
  cpsBigEval_sound
    (cpsCapturedArithmeticApplication_target captured argument)

theorem cpsBigEval_iff_fuelEvaluation (env : CPSEnv) (expr : CPSExpr)
    (value : CPSValue) :
    CPSBigEval env expr value ↔
      ∃ fuel, evalCPS fuel env expr = some value := by
  constructor
  · exact cpsBigEval_sound
  · rintro ⟨fuel, evaluation⟩
    exact evalCPS_complete fuel env expr value evaluation

def CPSNeverReturns (env : CPSEnv) (expr : CPSExpr) : Prop :=
  ∀ fuel, evalCPS fuel env expr = none

theorem cpsNeverReturns_iff_noBigEval (env : CPSEnv) (expr : CPSExpr) :
    CPSNeverReturns env expr ↔ ¬ ∃ value, CPSBigEval env expr value := by
  constructor
  · intro neverReturns ⟨value, evaluation⟩
    obtain ⟨fuel, runs⟩ := cpsBigEval_sound evaluation
    rw [neverReturns fuel] at runs
    cases runs
  · intro noEvaluation fuel
    cases result : evalCPS fuel env expr with
    | none => rfl
    | some value =>
        exact False.elim
          (noEvaluation ⟨value, evalCPS_complete fuel env expr value result⟩)

theorem cpsTransform_neverReturns_implies_noSourceEvaluation
    (neverReturns : CPSNeverReturns CPSEnv.nil (cpsTransform expr)) :
    ¬ ∃ sourceValue, FEval FEnv.nil expr sourceValue := by
  rintro ⟨sourceValue, sourceEval⟩
  obtain ⟨fuel, targetValue, runs, _⟩ :=
    cpsTransform_terminates sourceEval
  rw [neverReturns fuel] at runs
  cases runs

theorem closedNestedRecursiveCalls_cpsBigEval :
    CPSBigEval CPSEnv.nil (cpsTransform closedNestedRecursiveCalls)
      (.nat 23) :=
  evalCPS_complete 300 CPSEnv.nil
    (cpsTransform closedNestedRecursiveCalls) (.nat 23)
    closedNestedRecursiveCalls_cps

theorem closedNestedRecursiveCalls_preservation :
    FEval FEnv.nil closedNestedRecursiveCalls (.nat 23) ∧
    CPSBigEval CPSEnv.nil (cpsTransform closedNestedRecursiveCalls)
      (.nat 23) ∧
    CPSValueRel (.nat 23) (.nat 23) :=
  ⟨closedNestedRecursiveCalls_source,
    closedNestedRecursiveCalls_cpsBigEval, .nat 23⟩

def cpsNumericControlRegression : FExpr :=
  .letE (.int 0)
    (.ifZero
      (.add (.var 0) (.int 0))
      (.add (.var 0) (.int 17))
      (.int 99))

theorem cpsNumericControlRegression_form :
    CPSNumericForm cpsNumericControlRegression := by
  unfold cpsNumericControlRegression
  exact .letE (.int 0)
    (.ifZero
      (.add (.var 0) (.int 0))
      (.add (.var 0) (.int 17))
      (.int 99))
    (.int 0)
    (.ifZero
      (.add (.var 0) (.int 0))
      (.add (.var 0) (.int 17))
      (.int 99)
      (.add (.var 0) (.int 0) (.var 0) (.int 0))
      (.add (.var 0) (.int 17) (.var 0) (.int 17))
      (.int 99))

theorem cpsNumericControlRegression_source :
    FEval FEnv.nil cpsNumericControlRegression (.nat 17) := by
  unfold cpsNumericControlRegression
  let env : FEnv := .cons (.nat 0) .nil
  exact .letE .nil (.int 0)
    (.ifZero
      (.add (.var 0) (.int 0))
      (.add (.var 0) (.int 17))
      (.int 99))
    (.nat 0) (.nat 17) (.int .nil 0)
    (.ifZero env
      (.add (.var 0) (.int 0))
      (.add (.var 0) (.int 17))
      (.int 99)
      (.nat 17)
      (.add env (.var 0) (.int 0) 0 0
        (.var env 0 (.nat 0) rfl) (.int env 0))
      (.add env (.var 0) (.int 17) 0 17
        (.var env 0 (.nat 0) rfl) (.int env 17)))

theorem cpsNumericControlRegression_preserves :
    CPSBigEval CPSEnv.nil
      (cpsTransform cpsNumericControlRegression) (.nat 17) := by
  obtain ⟨targetValue, targetEval, valueRel⟩ :=
    cpsTransform_numericForm_preserves cpsNumericControlRegression_form
      cpsNumericControlRegression_source
  cases valueRel
  exact targetEval

theorem cpsNumericControlRegression_fuel :
    ∃ fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform cpsNumericControlRegression) = some (.nat 17) := by
  exact cpsBigEval_sound cpsNumericControlRegression_preserves

theorem cpsLambdaNumericArgumentRegression_preserves :
    FEval FEnv.nil
      (.app (.lam (.add (.var 0) (.int 7)))
        (.add (.int 2) (.int 3)))
      (.nat 12) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform
        (.app (.lam (.add (.var 0) (.int 7)))
          (.add (.int 2) (.int 3))))
      (.nat 12) ∧
    CPSValueRel (.nat 12) (.nat 12) := by
  exact cpsLambdaNumericArgument_preserves 5 12
    (.add (.int 2) (.int 3))
    (.add (.var 0) (.int 7))
    (.add (.int 2) (.int 3) (.int 2) (.int 3))
    (.add (.var 0) (.int 7) (.var 0) (.int 7))
    (.add FEnv.nil (.int 2) (.int 3) 2 3
      (.int FEnv.nil 2) (.int FEnv.nil 3))
    (.add (.cons (.nat 5) FEnv.nil)
      (.var 0) (.int 7) 5 7
      (.var _ 0 (.nat 5) rfl) (.int _ 7))

theorem cpsLambdaNumericArgumentRegression_fuel :
    ∃ fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform
          (.app (.lam (.add (.var 0) (.int 7)))
            (.add (.int 2) (.int 3))))
        = some (.nat 12) := by
  exact cpsBigEval_sound cpsLambdaNumericArgumentRegression_preserves.2.1

theorem cpsLambdaClosureArgumentRegression_preserves :
    FEval FEnv.nil
      (.app (.lam (.var 0)) (.lam (.var 0)))
      (.closure (.var 0) FEnv.nil) ∧
    ∃ targetValue,
      CPSBigEval CPSEnv.nil
        (cpsTransform (.app (.lam (.var 0)) (.lam (.var 0))))
        targetValue ∧
      CPSValueRel (.closure (.var 0) FEnv.nil) targetValue := by
  let identityClosure := FValue.closure (.var 0) FEnv.nil
  exact cpsLambdaApplicationFreeApplication_preserves identityClosure
    identityClosure (.lam (.var 0)) (.var 0)
    (.lam (.var 0))
    (.var 0)
    (.lam FEnv.nil (.var 0))
    (.var (.cons identityClosure FEnv.nil) 0 identityClosure rfl)

theorem cpsLambdaClosureArgumentRegression_fuel :
    ∃ targetValue fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform (.app (.lam (.var 0)) (.lam (.var 0))))
        = some targetValue ∧
      CPSValueRel (.closure (.var 0) FEnv.nil) targetValue := by
  obtain ⟨_, ⟨targetValue, targetEval, valueRel⟩⟩ :=
    cpsLambdaClosureArgumentRegression_preserves
  obtain ⟨fuel, runs⟩ := cpsBigEval_sound targetEval
  exact ⟨targetValue, fuel, runs, valueRel⟩

theorem cpsLambdaClosureResultRegression_preserves :
    FEval FEnv.nil
      (.app (.lam (.lam (.var 0))) (.int 4))
      (.closure (.var 0) (.cons (.nat 4) FEnv.nil)) ∧
    ∃ targetValue,
      CPSBigEval CPSEnv.nil
        (cpsTransform (.app (.lam (.lam (.var 0))) (.int 4)))
        targetValue ∧
      CPSValueRel
        (.closure (.var 0) (.cons (.nat 4) FEnv.nil)) targetValue := by
  let captured := FEnv.cons (.nat 4) FEnv.nil
  let result := FValue.closure (.var 0) captured
  exact cpsLambdaApplicationFreeApplication_preserves (.nat 4) result
    (.int 4) (.lam (.var 0))
    (.int 4)
    (.lam (.var 0))
    (.int FEnv.nil 4) (.lam captured (.var 0))

theorem cpsLambdaClosureResultRegression_fuel :
    ∃ targetValue fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform (.app (.lam (.lam (.var 0))) (.int 4)))
        = some targetValue ∧
      CPSValueRel
        (.closure (.var 0) (.cons (.nat 4) FEnv.nil)) targetValue := by
  obtain ⟨_, ⟨targetValue, targetEval, valueRel⟩⟩ :=
    cpsLambdaClosureResultRegression_preserves
  obtain ⟨fuel, runs⟩ := cpsBigEval_sound targetEval
  exact ⟨targetValue, fuel, runs, valueRel⟩

theorem cpsRecursiveClosureResultRegression_preserves :
    FEval FEnv.nil
      (.letRec (.lam (.var 0))
        (.app (.var 0) (.add (.int 2) (.int 2))))
      (.closure (.var 0)
        (.cons (.nat 4)
          (.cons (.recClosure (.lam (.var 0)) FEnv.nil) FEnv.nil))) ∧
    ∃ targetValue,
      CPSBigEval CPSEnv.nil
        (cpsTransform
          (.letRec (.lam (.var 0))
            (.app (.var 0) (.add (.int 2) (.int 2)))))
        targetValue ∧
      CPSValueRel
        (.closure (.var 0)
          (.cons (.nat 4)
            (.cons (.recClosure (.lam (.var 0)) FEnv.nil) FEnv.nil)))
        targetValue := by
  let recursiveClosure := FValue.recClosure (.lam (.var 0)) FEnv.nil
  let bodyEnv := FEnv.cons (.nat 4) (.cons recursiveClosure FEnv.nil)
  let result := FValue.closure (.var 0) bodyEnv
  obtain ⟨sourceEval, ⟨targetValue, targetEval, valueRel⟩⟩ :=
    cpsRecursiveApplicationFreeArgument_preserves (.nat 4) result
      (.add (.int 2) (.int 2)) (.lam (.var 0))
      (.add (.int 2) (.int 2) (.int 2) (.int 2))
      (.lam (.var 0))
      (.add (.cons recursiveClosure FEnv.nil)
        (.int 2) (.int 2) 2 2 (.int _ 2) (.int _ 2))
      (.lam bodyEnv (.var 0))
  simpa [bodyEnv, recursiveClosure] using
    (⟨sourceEval, ⟨targetValue, targetEval, valueRel⟩⟩ :
      FEval FEnv.nil
        (.letRec (.lam (.var 0))
          (.app (.var 0) (.add (.int 2) (.int 2))))
        result ∧
      ∃ target,
        CPSBigEval CPSEnv.nil
          (cpsTransform
            (.letRec (.lam (.var 0))
              (.app (.var 0) (.add (.int 2) (.int 2)))))
          target ∧
        CPSValueRel result target)

theorem cpsRecursiveClosureResultRegression_fuel :
    ∃ targetValue fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform
          (.letRec (.lam (.var 0))
            (.app (.var 0) (.add (.int 2) (.int 2)))))
        = some targetValue ∧
      CPSValueRel
        (.closure (.var 0)
          (.cons (.nat 4)
            (.cons (.recClosure (.lam (.var 0)) FEnv.nil) FEnv.nil)))
        targetValue := by
  obtain ⟨_, ⟨targetValue, targetEval, valueRel⟩⟩ :=
    cpsRecursiveClosureResultRegression_preserves
  obtain ⟨fuel, runs⟩ := cpsBigEval_sound targetEval
  exact ⟨targetValue, fuel, runs, valueRel⟩

def cpsNestedClosureApplicationRegression : FExpr :=
  .app
    (.app (.lam (.lam (.add (.var 0) (.var 1)))) (.int 4))
    (.int 9)

theorem cpsNestedClosureApplicationRegression_source :
    FEval FEnv.nil cpsNestedClosureApplicationRegression (.nat 13) := by
  unfold cpsNestedClosureApplicationRegression
  have inner :
      FEval FEnv.nil
        (.app (.lam (.lam (.add (.var 0) (.var 1)))) (.int 4))
        (.closure (.add (.var 0) (.var 1)) (.cons (.nat 4) FEnv.nil)) := by
    exact .appClosure FEnv.nil
      (.lam (.lam (.add (.var 0) (.var 1)))) (.int 4)
      (.lam (.add (.var 0) (.var 1))) FEnv.nil
      (.nat 4)
      (.closure (.add (.var 0) (.var 1)) (.cons (.nat 4) FEnv.nil))
      (.lam FEnv.nil (.lam (.add (.var 0) (.var 1))))
      (.int FEnv.nil 4)
      (.lam (.cons (.nat 4) FEnv.nil) (.add (.var 0) (.var 1)))
  exact .appClosure FEnv.nil
    (.app (.lam (.lam (.add (.var 0) (.var 1)))) (.int 4))
    (.int 9) (.add (.var 0) (.var 1))
    (.cons (.nat 4) FEnv.nil) (.nat 9) (.nat 13)
    inner (.int FEnv.nil 9)
    (.add (.cons (.nat 9) (.cons (.nat 4) FEnv.nil))
      (.var 0) (.var 1) 9 4
      (.var _ 0 (.nat 9) rfl)
      (.var _ 1 (.nat 4) rfl))

theorem cpsNestedClosureApplicationRegression_cps :
    CPSBigEval CPSEnv.nil
      (cpsTransform cpsNestedClosureApplicationRegression)
      (.nat 13) := by
  exact evalCPS_complete 300 CPSEnv.nil
    (cpsTransform cpsNestedClosureApplicationRegression) (.nat 13) (by rfl)

theorem cpsNestedClosureApplicationRegression_preserves :
    FEval FEnv.nil cpsNestedClosureApplicationRegression (.nat 13) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform cpsNestedClosureApplicationRegression)
      (.nat 13) ∧
    CPSValueRel (.nat 13) (.nat 13) :=
  ⟨cpsNestedClosureApplicationRegression_source,
    cpsNestedClosureApplicationRegression_cps, .nat 13⟩

theorem cpsNestedClosureApplicationRegression_fuel :
    ∃ fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform cpsNestedClosureApplicationRegression) =
          some (.nat 13) := by
  exact cpsBigEval_sound cpsNestedClosureApplicationRegression_cps

def cpsRecursiveNumericArgumentRegression : FExpr :=
  .letRec (.add (.var 0) (.int 1))
    (.app (.var 0) (.add (.int 2) (.int 3)))

theorem cpsRecursiveNumericArgumentRegression_preserves :
    FEval FEnv.nil cpsRecursiveNumericArgumentRegression (.nat 6) ∧
    CPSBigEval CPSEnv.nil
      (cpsTransform cpsRecursiveNumericArgumentRegression) (.nat 6) ∧
    CPSValueRel (.nat 6) (.nat 6) := by
  let recursiveValue :=
    FValue.recClosure (.add (.var 0) (.int 1)) FEnv.nil
  obtain ⟨sourceEval, ⟨targetValue, targetEval, valueRel⟩⟩ :=
    cpsRecursiveApplicationFreeArgument_preserves (.nat 5) (.nat 6)
    (.add (.int 2) (.int 3))
    (.add (.var 0) (.int 1))
    (.add (.int 2) (.int 3) (.int 2) (.int 3))
    (.add (.var 0) (.int 1) (.var 0) (.int 1))
    (.add (.cons recursiveValue FEnv.nil)
      (.int 2) (.int 3) 2 3
      (.int _ 2) (.int _ 3))
    (.add (.cons (.nat 5)
        (.cons recursiveValue FEnv.nil))
      (.var 0) (.int 1) 5 1
      (.var _ 0 (.nat 5) rfl) (.int _ 1))
  have targetValueEq : targetValue = .nat 6 := by
    cases valueRel
    rfl
  subst targetValue
  exact ⟨sourceEval, targetEval, .nat 6⟩

theorem cpsRecursiveNumericArgumentRegression_fuel :
    ∃ fuel,
      evalCPS fuel CPSEnv.nil
        (cpsTransform cpsRecursiveNumericArgumentRegression) =
          some (.nat 6) := by
  exact cpsBigEval_sound
    cpsRecursiveNumericArgumentRegression_preserves.2.1

def cpsRecursiveClosureArgumentRegression : FExpr :=
  .letRec (.var 0) (.app (.var 0) (.lam (.var 0)))

theorem cpsRecursiveClosureArgumentRegression_preserves :
    FEval FEnv.nil cpsRecursiveClosureArgumentRegression
      (.closure (.var 0)
        (.cons (.recClosure (.var 0) FEnv.nil) FEnv.nil)) ∧
    ∃ targetValue,
      CPSBigEval CPSEnv.nil
        (cpsTransform cpsRecursiveClosureArgumentRegression) targetValue ∧
      CPSValueRel
        (.closure (.var 0)
          (.cons (.recClosure (.var 0) FEnv.nil) FEnv.nil))
        targetValue := by
  let recursiveBody := FExpr.var 0
  let recursiveValue := FValue.recClosure recursiveBody FEnv.nil
  let argumentValue :=
    FValue.closure (.var 0) (.cons recursiveValue FEnv.nil)
  have argumentEval :
      FEval (.cons recursiveValue FEnv.nil)
        (.lam (.var 0)) argumentValue := by
    exact .lam (.cons recursiveValue FEnv.nil) (.var 0)
  have bodyEval :
      FEval (.cons argumentValue (.cons recursiveValue FEnv.nil))
        (.var 0) argumentValue := by
    exact .var _ 0 argumentValue rfl
  obtain ⟨sourceEval, targetResult⟩ :=
    cpsRecursiveApplicationFreeArgument_preserves argumentValue argumentValue
      (.lam (.var 0)) recursiveBody
      (.lam (.var 0))
      (.var 0)
      argumentEval bodyEval
  simpa [cpsRecursiveClosureArgumentRegression, recursiveBody,
    recursiveValue, argumentValue] using
    (show
      FEval FEnv.nil
          (.letRec recursiveBody
            (.app (.var 0) (.lam (.var 0)))) argumentValue ∧
        ∃ targetValue,
          CPSBigEval CPSEnv.nil
            (cpsTransform
              (.letRec recursiveBody
                (.app (.var 0) (.lam (.var 0))))) targetValue ∧
          CPSValueRel argumentValue targetValue from
      ⟨sourceEval, targetResult⟩)

theorem cpsRecursiveClosureArgumentRegression_terminates :
    ∃ fuel targetValue,
      evalCPS fuel CPSEnv.nil
        (cpsTransform cpsRecursiveClosureArgumentRegression) =
          some targetValue ∧
      CPSValueRel
        (.closure (.var 0)
          (.cons (.recClosure (.var 0) FEnv.nil) FEnv.nil))
        targetValue := by
  obtain ⟨_, ⟨targetValue, targetEval, valueRel⟩⟩ :=
    cpsRecursiveClosureArgumentRegression_preserves
  obtain ⟨fuel, runs⟩ := cpsBigEval_sound targetEval
  exact ⟨fuel, targetValue, runs, valueRel⟩

def cpsRecursiveClosureCaptureRegression : FExpr :=
  .letRec (.lam (.app (.var 0) (.var 1))) (.lam (.var 1))

theorem cpsRecursiveClosureCaptureRegression_preserves :
    FEval FEnv.nil cpsRecursiveClosureCaptureRegression
      (.closure (.var 1)
        (.cons
          (.recClosure (.lam (.app (.var 0) (.var 1))) FEnv.nil)
          FEnv.nil)) ∧
    ∃ targetValue,
      CPSBigEval CPSEnv.nil
        (cpsTransform cpsRecursiveClosureCaptureRegression) targetValue ∧
      CPSValueRel
        (.closure (.var 1)
          (.cons
            (.recClosure (.lam (.app (.var 0) (.var 1))) FEnv.nil)
            FEnv.nil))
        targetValue := by
  let recursiveBody := FExpr.lam (.app (.var 0) (.var 1))
  let sourceResult :=
    FValue.closure (.var 1)
      (.cons (.recClosure recursiveBody FEnv.nil) FEnv.nil)
  have sourceEval :
      FEval FEnv.nil
        (.letRec recursiveBody (.lam (.var 1))) sourceResult := by
    exact .letRec FEnv.nil recursiveBody (.lam (.var 1)) sourceResult
      (.lam (.cons (.recClosure recursiveBody FEnv.nil) FEnv.nil)
        (.var 1))
  obtain ⟨targetValue, targetEval, valueRel⟩ :=
    cpsTransform_applicationFreeForm_preserves
      (.letRec recursiveBody (.lam (.var 1))
        (.lam (.var 1)))
      sourceEval
  simpa [cpsRecursiveClosureCaptureRegression, recursiveBody, sourceResult]
    using
      (show
        FEval FEnv.nil cpsRecursiveClosureCaptureRegression sourceResult ∧
          ∃ targetValue,
            CPSBigEval CPSEnv.nil
              (cpsTransform cpsRecursiveClosureCaptureRegression)
              targetValue ∧
            CPSValueRel sourceResult targetValue from
        ⟨sourceEval, ⟨targetValue, targetEval, valueRel⟩⟩)

theorem cpsRecursiveClosureCaptureRegression_terminates :
    ∃ fuel targetValue,
      evalCPS fuel CPSEnv.nil
        (cpsTransform cpsRecursiveClosureCaptureRegression) =
          some targetValue ∧
      CPSValueRel
        (.closure (.var 1)
          (.cons
            (.recClosure (.lam (.app (.var 0) (.var 1))) FEnv.nil)
            FEnv.nil))
        targetValue := by
  obtain ⟨_, ⟨targetValue, targetEval, valueRel⟩⟩ :=
    cpsRecursiveClosureCaptureRegression_preserves
  obtain ⟨fuel, runs⟩ := cpsBigEval_sound targetEval
  exact ⟨fuel, targetValue, runs, valueRel⟩


theorem evalCPS_fuel_mono {fuel more : Nat} {env : CPSEnv}
    {expr : CPSExpr} {value : CPSValue}
    (runs : evalCPS fuel env expr = some value) (enough : fuel ≤ more) :
    evalCPS more env expr = some value := by
  induction fuel generalizing more env expr with
  | zero => simp [evalCPS] at runs
  | succ fuel ih =>
      cases more with
      | zero => omega
      | succ more =>
          have enough : fuel ≤ more := by omega
          cases expr <;> simp only [evalCPS] at runs ⊢
          all_goals
            repeat' first | split at runs | contradiction
            all_goals simp_all only
            all_goals first | assumption | exact ih runs enough

theorem evalCPS_result_unique {leftFuel rightFuel : Nat} {env : CPSEnv}
    {expr : CPSExpr} {left right : CPSValue}
    (leftRun : evalCPS leftFuel env expr = some left)
    (rightRun : evalCPS rightFuel env expr = some right) : left = right := by
  have leftMore := evalCPS_fuel_mono leftRun (Nat.le_max_left leftFuel rightFuel)
  have rightMore := evalCPS_fuel_mono rightRun (Nat.le_max_right leftFuel rightFuel)
  exact Option.some.inj (leftMore.symm.trans rightMore)

theorem cpsBigEval_deterministic {env : CPSEnv} {expr : CPSExpr}
    {left right : CPSValue} (leftEval : CPSBigEval env expr left)
    (rightEval : CPSBigEval env expr right) : left = right := by
  obtain ⟨leftFuel, leftRun⟩ := cpsBigEval_sound leftEval
  obtain ⟨rightFuel, rightRun⟩ := cpsBigEval_sound rightEval
  exact evalCPS_result_unique leftRun rightRun


theorem cpsTransform_eventually_returns
    (evaluation : FEval FEnv.nil expr sourceValue) :
    ∃ bound targetValue, CPSValueRel sourceValue targetValue ∧
      ∀ fuel, bound ≤ fuel →
        evalCPS fuel CPSEnv.nil (cpsTransform expr) = some targetValue := by
  obtain ⟨bound, targetValue, runs, related⟩ := cpsTransform_terminates evaluation
  exact ⟨bound, targetValue, related, fun _ enough => evalCPS_fuel_mono runs enough⟩

theorem cpsTransform_result_related
    (evaluation : FEval FEnv.nil expr sourceValue)
    (runs : evalCPS fuel CPSEnv.nil (cpsTransform expr) = some targetValue) :
    CPSValueRel sourceValue targetValue := by
  obtain ⟨_, _, sourceRun, related⟩ := cpsTransform_terminates evaluation
  have equal := evalCPS_result_unique sourceRun runs
  exact equal ▸ related

end Continuance
