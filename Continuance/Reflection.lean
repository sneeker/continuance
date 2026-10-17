import Continuance.Execution
import Continuance.FunctionSimulation

namespace Continuance

theorem fEnvCPSRel_lookup_reflects
    (related : FEnvCPSRel sourceEnv targetEnv vars)
    (indexed : vars[index]? = some name) :
    ∃ sourceValue targetValue,
      fLookup sourceEnv index = some sourceValue ∧
      cpsLookup targetEnv name = some targetValue ∧
      CPSValueRel sourceValue targetValue := by
  cases related with
  | nil => simp at indexed
  | cons value sourceEnv targetEnv targetValue head vars fresh valueRel restRel =>
      cases index with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at indexed
          subst name
          exact ⟨value, targetValue, rfl, by simp [cpsLookup], valueRel⟩
      | succ index =>
          obtain ⟨value, target, found, lookup, relation⟩ :=
            fEnvCPSRel_lookup_reflects restRel indexed
          have member : name ∈ vars := List.mem_of_getElem? indexed
          exact ⟨value, target, found, by
            simp [cpsLookup, show head ≠ name from fun h => fresh (h ▸ member), lookup],
            relation⟩
  | skip sourceEnv targetEnv targetName targetValue vars fresh restRel =>
      obtain ⟨value, target, found, lookup, relation⟩ :=
        fEnvCPSRel_lookup_reflects restRel indexed
      have member : name ∈ vars := List.mem_of_getElem? indexed
      exact ⟨value, target, found, by
        simp [cpsLookup, show targetName ≠ name from fun h => fresh (h ▸ member), lookup],
        relation⟩

def CPSBackward (bound : Nat) (sourceEnv : FEnv) (vars : List Nat)
    (context : List (CPSAtom × CPSValue))
    (continuation : CPSAtom → Nat → CPSExpr) (post : FValue → Prop)
    (result : CPSValue) : Prop :=
  ∀ fuel, fuel ≤ bound → ∀ env supply atom sourceValue targetValue,
    FEnvCPSRel sourceEnv env vars → CPSNamesBelow env supply →
    varsBelow vars supply → CPSAtomContextHolds env context →
    cpsAtomValue env atom = some targetValue → CPSValueRel sourceValue targetValue →
    evalCPS fuel env (continuation atom supply) = some result → post sourceValue

theorem cpsAtomContextHolds_cons
    (holds : CPSAtomContextHolds env context)
    (found : cpsAtomValue env atom = some value) :
    CPSAtomContextHolds env ((atom, value) :: context) := by
  intro a v member
  rcases List.mem_cons.mp member with equal | member
  · cases equal
    exact found
  · exact holds a v member

theorem cpsAtomContextHolds_tail
    (holds : CPSAtomContextHolds env ((atom, value) :: context)) :
    CPSAtomContextHolds env context := by
  intro a v member
  exact holds a v (List.mem_cons_of_mem _ member)

theorem cpsBackward_jump
    (backward : CPSBackward bound caller vars context continuation post result)
    (related : FEnvCPSRel caller captured vars)
    (names : CPSNamesBelow captured supply) (variables : varsBelow vars supply)
    (holds : CPSAtomContextHolds captured context) (enough : inner ≤ bound)
    (kontName : Nat) :
    CPSBackward inner callSource callVars
      [(.var kontName, .continuation (supply + 1)
        (continuation (.var (supply + 1)) (supply + 2)) captured)]
      (fun atom _ => .jump (.var kontName) atom) post result := by
  intro n hn e s a v t rel ns vs ctx av vr run
  have kont := ctx (.var kontName)
    (.continuation (supply + 1)
      (continuation (.var (supply + 1)) (supply + 2)) captured) (by simp)
  cases n with
  | zero => simp [evalCPS] at run
  | succ n =>
      have fresh : supply + 1 ∉ vars := by
        intro member
        have := variables (supply + 1) member
        omega
      apply backward n (by omega) (.bind (supply + 1) t captured) (supply + 2)
        (.var (supply + 1)) v t
        (.skip caller captured (supply + 1) t vars fresh related)
        (cpsNamesBelow_bind (cpsNamesBelow_mono names (by omega)) (by omega) t)
        (varsBelow_mono variables (by omega))
        (cpsAtomContextHolds_bind captured context (supply + 1) t
          (cpsNamesBelow_mono names (by omega)) holds)
      · simp [cpsAtomValue, cpsLookup]
      · exact vr
      · simpa [evalCPS, kont, av] using run

theorem evalCPS_guard_nat (found : cpsAtomValue env atom = some (.nat value)) :
    evalCPS (fuel + 1) env (cpsGuard atom body) = evalCPS fuel env body := by
  cases value <;> simp [cpsGuard, evalCPS, found]

theorem cpsCompile_reflects (fuel : Nat) (expr : FExpr)
    (related : FEnvCPSRel sourceEnv env vars)
    (names : CPSNamesBelow env supply) (variables : varsBelow vars supply)
    (holds : CPSAtomContextHolds env context)
    (backward : CPSBackward fuel sourceEnv vars context continuation post result)
    (runs : evalCPS fuel env (cpsCompile expr vars supply continuation) = some result) :
    ∃ value, FEval sourceEnv expr value ∧ post value := by
  cases expr with
  | int value =>
      exact ⟨.nat value, .int _ _, backward fuel (by omega) env supply (.int value)
        (.nat value) (.nat value) related names variables holds rfl (.nat value) runs⟩
  | var index =>
      cases indexed : vars[index]? with
      | none =>
          cases fuel <;> simp [cpsCompile, indexed, evalCPS, cpsAtomValue] at runs
      | some name =>
          obtain ⟨value, target, found, lookup, relation⟩ :=
            fEnvCPSRel_lookup_reflects related indexed
          exact ⟨value, .var _ _ _ found, backward fuel (by omega) env supply
            (.var name) value target related names variables holds lookup relation
            (by simpa [cpsCompile, indexed] using runs)⟩
  | lam body =>
      cases fuel with
      | zero => simp [evalCPS] at runs
      | succ fuel =>
          let target := CPSValue.closure (supply + 1) (supply + 2)
            (cpsCompile body ((supply + 1) :: vars) (supply + 3)
              (fun value _ => .jump (.var (supply + 2)) value)) env
          have fresh : supply ∉ vars := by
            intro member
            have := variables supply member
            omega
          have extended := FEnvCPSRel.skip sourceEnv env supply target vars fresh related
          have nextNames := cpsNamesBelow_bind names (show supply < supply + 3 by omega) target
          have nextVariables := varsBelow_mono variables (show supply ≤ supply + 3 by omega)
          have nextHolds := cpsAtomContextHolds_bind env context supply target names holds
          refine ⟨.closure body sourceEnv, .lam _ _, ?_⟩
          apply backward fuel (by omega) (.bind supply target env) (supply + 3)
            (.var supply) (.closure body sourceEnv) target extended nextNames nextVariables
            nextHolds
          · simp [cpsAtomValue, cpsLookup]
          · exact cps_lambda_value_rel related body supply names variables
          · simpa [cpsCompile, evalCPS, target] using runs
  | letE bound body =>
      let next := fun atom nextSupply => CPSExpr.letVal nextSupply atom
        (cpsCompile body (nextSupply :: vars) (nextSupply + 1) continuation)
      have nextBackward : CPSBackward fuel sourceEnv vars context next
          (fun value => FEval sourceEnv bound value →
            ∃ resultValue, FEval sourceEnv (.letE bound body) resultValue ∧ post resultValue)
          result := by
        intro remaining enough targetEnv nextSupply atom value targetValue
          relation nextNames nextVariables nextHolds atomEval valueRel execution boundEval
        cases remaining with
        | zero => simp [evalCPS] at execution
        | succ remaining =>
            have fresh : nextSupply ∉ vars := by
              intro member
              have := nextVariables nextSupply member
              omega
            have bodyBackward : CPSBackward remaining (.cons value sourceEnv)
                (nextSupply :: vars) context continuation post result := by
              intro n hn e s a v t rel ns vs ctx atomValue relValue run
              exact backward n (by omega) e s a v t
                (fEnvCPSRel_dropHead value sourceEnv e nextSupply vars rel fresh)
                ns (fun name member => vs name (List.mem_cons_of_mem _ member))
                ctx atomValue relValue run
            obtain ⟨output, bodyEval, outputPost⟩ := cpsCompile_reflects remaining body
              (fEnvCPSRel_bindValue relation valueRel fresh)
              (cpsNamesBelow_bind nextNames (by omega) targetValue)
              (varsBelow_cons vars nextSupply nextVariables)
              (cpsAtomContextHolds_bind targetEnv context nextSupply targetValue nextNames nextHolds)
              bodyBackward (by simpa [next, evalCPS, atomEval] using execution)
            exact ⟨output, .letE _ _ _ _ _ boundEval bodyEval, outputPost⟩
      obtain ⟨value, evaluation, finish⟩ := cpsCompile_reflects fuel bound related names
        variables holds nextBackward (by simpa [cpsCompile, next] using runs)
      exact finish evaluation
  | letRec fn body =>
      cases fuel with
      | zero => simp [evalCPS] at runs
      | succ fuel =>
          let target := CPSValue.recClosure supply (supply + 1) (supply + 2)
            (cpsCompile fn ((supply + 1) :: supply :: vars) (supply + 3)
              (fun value _ => .jump (.var (supply + 2)) value)) env
          have fresh : supply ∉ vars := by
            intro member
            have := variables supply member
            omega
          have bodyBackward : CPSBackward fuel (.cons (.recClosure fn sourceEnv) sourceEnv)
              (supply :: vars) context continuation post result := by
            intro n hn e s a v t rel ns vs ctx atomValue relValue run
            exact backward n (by omega) e s a v t
              (fEnvCPSRel_dropHead (.recClosure fn sourceEnv) sourceEnv e supply vars rel fresh)
              ns (fun name member => vs name (List.mem_cons_of_mem _ member))
              ctx atomValue relValue run
          have nextVariables : varsBelow (supply :: vars) (supply + 3) :=
            varsBelow_mono (varsBelow_cons vars supply variables) (by omega)
          obtain ⟨output, evaluation, outputPost⟩ := cpsCompile_reflects fuel body
            (fEnvCPSRel_bindRecClosure related fn supply fresh names variables)
            (cpsNamesBelow_bind names (show supply < supply + 3 by omega) target)
            nextVariables (cpsAtomContextHolds_bind env context supply target names holds)
            bodyBackward (by simpa [cpsCompile, evalCPS, target] using runs)
          exact ⟨output, .letRec _ _ _ _ evaluation, outputPost⟩
  | add left right =>
      let rightK := fun leftAtom rightAtom nextSupply =>
        CPSExpr.letAdd nextSupply leftAtom rightAtom
          (continuation (.var nextSupply) (nextSupply + 1))
      let leftK := fun leftAtom nextSupply =>
        cpsGuard leftAtom (cpsCompile right vars nextSupply (rightK leftAtom))
      have leftBackward : CPSBackward fuel sourceEnv vars context leftK
          (fun value => FEval sourceEnv left value →
            ∃ output, FEval sourceEnv (.add left right) output ∧ post output) result := by
        intro n hn e s a lv lt rel ns vs ctx atomLeft relatedLeft runLeft evalLeft
        have numeric : ∃ value, lv = .nat value ∧ lt = .nat value := by
          cases relatedLeft with
          | nat value => exact ⟨value, rfl, rfl⟩
          | closure => cases n <;> simp [leftK, cpsGuard, evalCPS, atomLeft] at runLeft
          | recClosure => cases n <;> simp [leftK, cpsGuard, evalCPS, atomLeft] at runLeft
        obtain ⟨leftNumber, rfl, rfl⟩ := numeric
        cases n with
        | zero => simp [evalCPS] at runLeft
        | succ n =>
            have rightBackward : CPSBackward n sourceEnv vars ((a, .nat leftNumber) :: context)
                (rightK a)
                (fun value => FEval sourceEnv right value →
                  ∃ output, FEval sourceEnv (.add left right) output ∧ post output) result := by
              intro m hm re rs ra rv rt rr rn rvs rc atomRight relatedRight runRight evalRight
              have savedLeft := rc a (.nat leftNumber) (by simp)
              have oldContext := cpsAtomContextHolds_tail rc
              cases m with
              | zero => simp [evalCPS] at runRight
              | succ m =>
                  cases relatedRight <;>
                    simp only [rightK, evalCPS, savedLeft, atomRight] at runRight
                  all_goals first
                    | contradiction
                    | skip
                  rename_i rightValue
                  have fresh : rs ∉ vars := by
                    intro member
                    have := rvs rs member
                    omega
                  refine ⟨.nat (leftNumber + rightValue),
                    .add _ _ _ _ _ evalLeft evalRight, ?_⟩
                  apply backward m (by omega) (.bind rs (.nat (leftNumber + rightValue)) re)
                    (rs + 1) (.var rs) (.nat (leftNumber + rightValue))
                    (.nat (leftNumber + rightValue))
                    (.skip sourceEnv re rs (.nat (leftNumber + rightValue)) vars fresh rr)
                    (cpsNamesBelow_bind rn (by omega) _)
                    (varsBelow_mono rvs (by omega))
                    (cpsAtomContextHolds_bind re context rs _ rn oldContext)
                  · simp [cpsAtomValue, cpsLookup]
                  · exact .nat _
                  · exact runRight
            obtain ⟨value, evaluation, finish⟩ := cpsCompile_reflects n right rel ns vs
              (cpsAtomContextHolds_cons ctx atomLeft) rightBackward
              (by simpa only [leftK, evalCPS_guard_nat atomLeft] using runLeft)
            exact finish evaluation
      obtain ⟨value, evaluation, finish⟩ := cpsCompile_reflects fuel left related names
        variables holds leftBackward (by simpa [cpsCompile, leftK, rightK] using runs)
      exact finish evaluation
  | ifZero test yes no =>
      let testK := fun atom nextSupply => CPSExpr.branchZero atom
        (cpsCompile yes vars nextSupply continuation)
        (cpsCompile no vars nextSupply continuation)
      have testBackward : CPSBackward fuel sourceEnv vars context testK
          (fun value => FEval sourceEnv test value →
            ∃ output, FEval sourceEnv (.ifZero test yes no) output ∧ post output) result := by
        intro n hn e s a v t rel ns vs ctx atomEval valueRel execution testEval
        cases n with
        | zero => simp [evalCPS] at execution
        | succ n =>
            cases valueRel <;> simp only [testK, evalCPS, atomEval] at execution
            all_goals first | contradiction | skip
            rename_i value
            have smallerBackward : CPSBackward n sourceEnv vars context continuation post result := by
              intro m hm te ts ta sv tv tr tn tvars tc av vr run
              exact backward m (by omega) te ts ta sv tv tr tn tvars tc av vr run
            cases value with
            | zero =>
                obtain ⟨output, branchEval, outputPost⟩ := cpsCompile_reflects n yes
                  rel ns vs ctx smallerBackward execution
                exact ⟨output, .ifZero _ _ _ _ _ testEval branchEval, outputPost⟩
            | succ value =>
                obtain ⟨output, branchEval, outputPost⟩ := cpsCompile_reflects n no
                  rel ns vs ctx smallerBackward execution
                exact ⟨output, .ifNonzero _ _ _ _ _ _ testEval (by omega) branchEval, outputPost⟩
      obtain ⟨value, evaluation, finish⟩ := cpsCompile_reflects fuel test related names
        variables holds testBackward (by simpa [cpsCompile, testK] using runs)
      exact finish evaluation
  | app fn arg =>
      let argK := fun fnAtom argAtom nextSupply => CPSExpr.letCont nextSupply
        (nextSupply + 1) (continuation (.var (nextSupply + 1)) (nextSupply + 2))
        (.apply fnAtom argAtom (.var nextSupply))
      let fnK := fun fnAtom nextSupply => cpsCompile arg vars nextSupply (argK fnAtom)
      have fnBackward : CPSBackward fuel sourceEnv vars context fnK
          (fun value => FEval sourceEnv fn value →
            ∃ output, FEval sourceEnv (.app fn arg) output ∧ post output) result := by
        intro n hn e s a fv ft rel ns vs ctx fnAtom fnRelation fnRun fnEval
        have argBackward : CPSBackward n sourceEnv vars ((a, ft) :: context) (argK a)
            (fun value => FEval sourceEnv arg value →
              ∃ output, FEval sourceEnv (.app fn arg) output ∧ post output) result := by
          intro m hm re rs ra av targetArg rr rn rvs rc argAtom argRelation argRun argEval
          cases m with
          | zero => simp [evalCPS] at argRun
          | succ m =>
              let targetKont := CPSValue.continuation (rs + 1)
                (continuation (.var (rs + 1)) (rs + 2)) re
              have extendedContext := cpsAtomContextHolds_bind re
                ((ra, targetArg) :: (a, ft) :: context) rs targetKont rn
                (cpsAtomContextHolds_cons rc argAtom)
              have functionFound := extendedContext a ft (by simp)
              have argumentFound := extendedContext ra targetArg (by simp)
              have kontFound : cpsAtomValue (.bind rs targetKont re) (.var rs) = some targetKont := by
                simp [cpsAtomValue, cpsLookup]
              have applicationRun : evalCPS m (.bind rs targetKont re)
                  (.apply a ra (.var rs)) = some result := by
                simpa [argK, evalCPS, targetKont] using argRun
              cases m with
              | zero => simp [evalCPS] at applicationRun
              | succ remaining =>
                  cases fnRelation with
                  | nat value =>
                      simp [evalCPS, functionFound, argumentFound] at applicationRun
                  | closure body captured targetCaptured argName kontName closureSupply
                      capturedVars argEq kontEq capturedNames capturedVariables capturedRelated =>
                      have argFresh : argName ∉ capturedVars := by
                        intro member
                        have := capturedVariables argName member
                        omega
                      have kontFresh : kontName ∉ capturedVars := by
                        intro member
                        have := capturedVariables kontName member
                        omega
                      have different : argName ≠ kontName := by omega
                      have callRelated := fEnvCPSRel_closureCall capturedRelated argRelation
                        argFresh kontFresh (targetKont := targetKont)
                      have callNames : CPSNamesBelow
                          (.bind argName targetArg (.bind kontName targetKont targetCaptured))
                          (closureSupply + 3) :=
                        .bind _ _ _ _ (by omega)
                          (.bind _ _ _ _ (by omega)
                            (cpsNamesBelow_mono capturedNames (by omega)))
                      have callVariables : varsBelow (argName :: capturedVars) (closureSupply + 3) := by
                        intro name member
                        rcases List.mem_cons.mp member with equal | member
                        · subst name; omega
                        · have := capturedVariables name member; omega
                      have callContext : CPSAtomContextHolds
                          (.bind argName targetArg (.bind kontName targetKont targetCaptured))
                          [(.var kontName, targetKont)] := by
                        intro atom value member
                        simp only [List.mem_singleton, Prod.mk.injEq] at member
                        obtain ⟨rfl, rfl⟩ := member
                        simp [cpsAtomValue, cpsLookup, different]
                      have bodyBackward := cpsBackward_jump (callSource := .cons av captured)
                        (callVars := argName :: capturedVars) backward rr rn rvs
                        (cpsAtomContextHolds_tail rc)
                        (show remaining ≤ fuel by omega) kontName
                      obtain ⟨output, bodyEval, outputPost⟩ := cpsCompile_reflects remaining body
                        callRelated callNames callVariables callContext bodyBackward
                        (by simpa [evalCPS, functionFound, argumentFound, kontFound] using applicationRun)
                      exact ⟨output, .appClosure _ _ _ _ _ _ _ fnEval argEval bodyEval, outputPost⟩
                  | recClosure body captured targetCaptured fnName argName kontName closureSupply
                      capturedVars fnEq argEq kontEq capturedNames capturedVariables capturedRelated =>
                      have fnFresh : fnName ∉ capturedVars := by
                        intro member
                        have := capturedVariables fnName member
                        omega
                      have argFresh : argName ∉ fnName :: capturedVars := by
                        intro member
                        rcases List.mem_cons.mp member with equal | member
                        · omega
                        · have := capturedVariables argName member; omega
                      have kontFresh : kontName ∉ capturedVars := by
                        intro member
                        have := capturedVariables kontName member
                        omega
                      have argDifferent : argName ≠ kontName := by omega
                      have fnDifferent : fnName ≠ kontName := by omega
                      have selfRelated := CPSValueRel.recClosure body captured targetCaptured
                        fnName argName kontName closureSupply capturedVars fnEq argEq kontEq
                        capturedNames capturedVariables capturedRelated
                      have callRelated := fEnvCPSRel_recClosureCall capturedRelated selfRelated
                        argRelation fnName argName kontName targetKont fnFresh argFresh kontFresh
                      have callNames : CPSNamesBelow
                          (.bind argName targetArg
                            (.bind fnName
                              (.recClosure fnName argName kontName
                                (cpsCompile body (argName :: fnName :: capturedVars) (closureSupply + 3)
                                  (fun value _ => .jump (.var kontName) value)) targetCaptured)
                              (.bind kontName targetKont targetCaptured)))
                          (closureSupply + 3) :=
                        .bind _ _ _ _ (by omega)
                          (.bind _ _ _ _ (by omega)
                            (.bind _ _ _ _ (by omega)
                              (cpsNamesBelow_mono capturedNames (by omega))))
                      have callVariables : varsBelow (argName :: fnName :: capturedVars)
                          (closureSupply + 3) := by
                        intro name member
                        simp only [List.mem_cons] at member
                        rcases member with equal | equal | member
                        · subst name; omega
                        · subst name; omega
                        · have := capturedVariables name member; omega
                      have callContext : CPSAtomContextHolds
                          (.bind argName targetArg
                            (.bind fnName
                              (.recClosure fnName argName kontName
                                (cpsCompile body (argName :: fnName :: capturedVars) (closureSupply + 3)
                                  (fun value _ => .jump (.var kontName) value)) targetCaptured)
                              (.bind kontName targetKont targetCaptured)))
                          [(.var kontName, targetKont)] := by
                        intro atom value member
                        simp only [List.mem_singleton, Prod.mk.injEq] at member
                        obtain ⟨rfl, rfl⟩ := member
                        simp [cpsAtomValue, cpsLookup, argDifferent, fnDifferent]
                      have bodyBackward := cpsBackward_jump
                        (callSource := .cons av (.cons (.recClosure body captured) captured))
                        (callVars := argName :: fnName :: capturedVars) backward rr rn rvs
                        (cpsAtomContextHolds_tail rc)
                        (show remaining ≤ fuel by omega) kontName
                      obtain ⟨output, bodyEval, outputPost⟩ := cpsCompile_reflects remaining body
                        callRelated callNames callVariables callContext bodyBackward
                        (by simpa [evalCPS, functionFound, argumentFound, kontFound] using applicationRun)
                      exact ⟨output, .appRecClosure _ _ _ _ _ _ _ fnEval argEval bodyEval, outputPost⟩
        obtain ⟨value, evaluation, finish⟩ := cpsCompile_reflects n arg rel ns vs
          (cpsAtomContextHolds_cons ctx fnAtom) argBackward (by simpa [fnK] using fnRun)
        exact finish evaluation
      obtain ⟨value, evaluation, finish⟩ := cpsCompile_reflects fuel fn related names
        variables holds fnBackward (by simpa [cpsCompile, fnK, argK] using runs)
      exact finish evaluation
termination_by (fuel, sizeOf expr)
decreasing_by
  all_goals simp_wf
  all_goals first | subst expr | skip
  all_goals simp only [Prod.lex_def, FExpr.add.sizeOf_spec, FExpr.letE.sizeOf_spec,
    FExpr.ifZero.sizeOf_spec, FExpr.app.sizeOf_spec, FExpr.letRec.sizeOf_spec]
  all_goals try simp only [Nat.lt_irrefl, false_or, true_and]
  all_goals omega


theorem cpsTransform_termination_reflects
    (runs : evalCPS fuel CPSEnv.nil (cpsTransform expr) = some targetValue) :
    ∃ sourceValue, FEval FEnv.nil expr sourceValue ∧ CPSValueRel sourceValue targetValue := by
  have cpsAtomValue_halt (env : CPSEnv) : cpsAtomValue env .halt = some .halt := rfl
  have backward : CPSBackward fuel FEnv.nil [] [] (fun atom _ => .jump .halt atom)
      (fun value => CPSValueRel value targetValue) targetValue := by
    intro n hn env supply atom sourceValue targetValue' related names variables
      context atomValue valueRel execution
    cases n with
    | zero => simp [evalCPS] at execution
    | succ n =>
        have equal : targetValue' = targetValue := by
          simpa only [evalCPS, cpsAtomValue_halt, atomValue, Option.some.injEq] using execution
        exact equal ▸ valueRel
  exact cpsCompile_reflects fuel expr (.nil .nil) (.nil 0)
    (by intro name member; simp at member)
    (by intro atom value member; simp at member)
    backward runs

theorem cpsTransform_bigEval_reflects
    (evaluation : CPSBigEval CPSEnv.nil (cpsTransform expr) targetValue) :
    ∃ sourceValue, FEval FEnv.nil expr sourceValue ∧ CPSValueRel sourceValue targetValue := by
  obtain ⟨fuel, runs⟩ := cpsBigEval_sound evaluation
  exact cpsTransform_termination_reflects runs

theorem cpsTransform_termination_iff (expr : FExpr) :
    (∃ targetValue, CPSBigEval CPSEnv.nil (cpsTransform expr) targetValue) ↔
      ∃ sourceValue, FEval FEnv.nil expr sourceValue := by
  constructor
  · rintro ⟨targetValue, evaluation⟩
    obtain ⟨sourceValue, sourceEval, _⟩ := cpsTransform_bigEval_reflects evaluation
    exact ⟨sourceValue, sourceEval⟩
  · rintro ⟨sourceValue, evaluation⟩
    obtain ⟨targetValue, targetEval, _⟩ := cpsTransform_eval_preservation evaluation
    exact ⟨targetValue, targetEval⟩


theorem cpsTransform_source_divergence_neverReturns
    (diverges : FDiverges ⟨.eval expr, .nil, []⟩) :
    CPSNeverReturns .nil (cpsTransform expr) := by
  intro fuel
  cases runs : evalCPS fuel .nil (cpsTransform expr) with
  | none => rfl
  | some value =>
      obtain ⟨sourceValue, evaluation, related⟩ := cpsTransform_termination_reflects runs
      exact False.elim (feval_not_diverging evaluation diverges)

end Continuance
