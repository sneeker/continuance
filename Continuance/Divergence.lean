import Continuance.Reflection
import Continuance.Completion

namespace Continuance

theorem fstep_not_diverging (step : FStep first next) (stops : ¬ FDiverges next) :
    ¬ FDiverges first := fun diverges => stops (fstep_preserves_divergence step diverges)

theorem fnormal_not_diverging (normal : FNormal config) : ¬ FDiverges config := by
  intro diverges
  obtain ⟨next, step, rest⟩ := diverges 1
  exact normal ⟨next, step⟩

theorem fEnvCPSRel_missing (related : FEnvCPSRel sourceEnv targetEnv vars)
    (missing : vars[index]? = none) : fLookup sourceEnv index = none := by
  cases found : fLookup sourceEnv index with
  | none => rfl
  | some value =>
      obtain ⟨name, indexed⟩ := fEnvCPSRel_index related found
      rw [missing] at indexed
      cases indexed

def CPSFailureBackward (bound : Nat) (sourceEnv : FEnv) (vars : List Nat)
    (context : List (CPSAtom × CPSValue))
    (continuation : CPSAtom → Nat → CPSExpr) (kont : List FFrame) : Prop :=
  ∀ fuel, fuel ≤ bound → ∀ env supply atom sourceValue targetValue,
    FEnvCPSRel sourceEnv env vars → CPSNamesBelow env supply →
    varsBelow vars supply → CPSAtomContextHolds env context →
    cpsAtomValue env atom = some targetValue → CPSValueRel sourceValue targetValue →
    evalCPSResult fuel env (continuation atom supply) = .stuck →
    ¬ FDiverges ⟨.ret sourceValue, sourceEnv, kont⟩

theorem evalCPSResult_guard_nat (found : cpsAtomValue env atom = some (.nat value)) :
    evalCPSResult (fuel + 1) env (cpsGuard atom body) = evalCPSResult fuel env body := by
  cases value <;> simp [cpsGuard, evalCPSResult, found]

theorem cpsFailureBackward_jump
    (backward : CPSFailureBackward bound caller vars context continuation kont)
    (related : FEnvCPSRel caller captured vars)
    (names : CPSNamesBelow captured supply) (variables : varsBelow vars supply)
    (holds : CPSAtomContextHolds captured context) (enough : inner ≤ bound)
    (kontName : Nat) :
    CPSFailureBackward inner callSource callVars
      [(.var kontName, .continuation (supply + 1)
        (continuation (.var (supply + 1)) (supply + 2)) captured)]
      (fun atom _ => .jump (.var kontName) atom) (.restore caller :: kont) := by
  intro n hn e s a v t rel ns vs ctx av vr run
  have targetKont := ctx (.var kontName)
    (.continuation (supply + 1)
      (continuation (.var (supply + 1)) (supply + 2)) captured) (by simp)
  cases n with
  | zero => simp [evalCPSResult] at run
  | succ n =>
      have fresh : supply + 1 ∉ vars := by
        intro member
        have := variables (supply + 1) member
        omega
      apply fstep_not_diverging (FStep.restore callSource caller kont v)
      apply backward n (by omega) (.bind (supply + 1) t captured) (supply + 2)
        (.var (supply + 1)) v t
        (.skip caller captured (supply + 1) t vars fresh related)
        (cpsNamesBelow_bind (cpsNamesBelow_mono names (by omega)) (by omega) t)
        (varsBelow_mono variables (by omega))
        (cpsAtomContextHolds_bind captured context (supply + 1) t
          (cpsNamesBelow_mono names (by omega)) holds)
      · simp [cpsAtomValue, cpsLookup]
      · exact vr
      · simpa [evalCPSResult, targetKont, av] using run

theorem cpsCompile_failure_reflects (fuel : Nat) (expr : FExpr) (kont : List FFrame)
    (related : FEnvCPSRel sourceEnv env vars)
    (names : CPSNamesBelow env supply) (variables : varsBelow vars supply)
    (holds : CPSAtomContextHolds env context)
    (backward : CPSFailureBackward fuel sourceEnv vars context continuation kont)
    (runs : evalCPSResult fuel env (cpsCompile expr vars supply continuation) = .stuck) :
    ¬ FDiverges ⟨.eval expr, sourceEnv, kont⟩ := by
  cases expr with
  | int value =>
      exact fstep_not_diverging (.int sourceEnv kont value)
        (backward fuel (by omega) env supply (.int value) (.nat value) (.nat value)
          related names variables holds rfl (.nat value) runs)
  | var index =>
      cases indexed : vars[index]? with
      | none =>
          have missing := fEnvCPSRel_missing related indexed
          apply fnormal_not_diverging
          rintro ⟨next, step⟩
          cases step with
          | var env kont index value found => simp [missing] at found
      | some name =>
          obtain ⟨value, target, found, lookup, relation⟩ :=
            fEnvCPSRel_lookup_reflects related indexed
          exact fstep_not_diverging (.var sourceEnv kont index value found)
            (backward fuel (by omega) env supply (.var name) value target related names
              variables holds lookup relation (by simpa [cpsCompile, indexed] using runs))
  | lam body =>
      cases fuel with
      | zero => simp [evalCPSResult] at runs
      | succ fuel =>
          let target := CPSValue.closure (supply + 1) (supply + 2)
            (cpsCompile body ((supply + 1) :: vars) (supply + 3)
              (fun value _ => .jump (.var (supply + 2)) value)) env
          have fresh : supply ∉ vars := by
            intro member
            have := variables supply member
            omega
          apply fstep_not_diverging (.lam sourceEnv kont body)
          apply backward fuel (by omega) (.bind supply target env) (supply + 3)
            (.var supply) (.closure body sourceEnv) target
            (.skip sourceEnv env supply target vars fresh related)
            (cpsNamesBelow_bind names (by omega) target)
            (varsBelow_mono variables (by omega))
            (cpsAtomContextHolds_bind env context supply target names holds)
          · simp [cpsAtomValue, cpsLookup]
          · exact cps_lambda_value_rel related body supply names variables
          · simpa [cpsCompile, evalCPSResult, target] using runs
  | letE bound body =>
      let next := fun atom nextSupply => CPSExpr.letVal nextSupply atom
        (cpsCompile body (nextSupply :: vars) (nextSupply + 1) continuation)
      have nextBackward : CPSFailureBackward fuel sourceEnv vars context next
          (.bindBody body sourceEnv :: kont) := by
        intro remaining enough targetEnv nextSupply atom value targetValue
          relation nextNames nextVariables nextHolds atomEval valueRel execution
        cases remaining with
        | zero => simp [evalCPSResult] at execution
        | succ remaining =>
            have fresh : nextSupply ∉ vars := by
              intro member
              have := nextVariables nextSupply member
              omega
            have bodyBackward : CPSFailureBackward remaining (.cons value sourceEnv)
                (nextSupply :: vars) context continuation (.restore sourceEnv :: kont) := by
              intro n hn e s a v t rel ns vs ctx atomValue relValue run
              apply fstep_not_diverging (.restore (.cons value sourceEnv) sourceEnv kont v)
              exact backward n (by omega) e s a v t
                (fEnvCPSRel_dropHead value sourceEnv e nextSupply vars rel fresh)
                ns (fun name member => vs name (List.mem_cons_of_mem _ member))
                ctx atomValue relValue run
            apply fstep_not_diverging (.bindBody sourceEnv sourceEnv kont body value)
            exact cpsCompile_failure_reflects remaining body (.restore sourceEnv :: kont)
              (fEnvCPSRel_bindValue relation valueRel fresh)
              (cpsNamesBelow_bind nextNames (by omega) targetValue)
              (varsBelow_cons vars nextSupply nextVariables)
              (cpsAtomContextHolds_bind targetEnv context nextSupply targetValue nextNames nextHolds)
              bodyBackward (by simpa [next, evalCPSResult, atomEval] using execution)
      apply fstep_not_diverging (.letE sourceEnv kont bound body)
      exact cpsCompile_failure_reflects fuel bound (.bindBody body sourceEnv :: kont)
        related names variables holds nextBackward (by simpa [cpsCompile, next] using runs)
  | letRec fn body =>
      cases fuel with
      | zero => simp [evalCPSResult] at runs
      | succ fuel =>
          let target := CPSValue.recClosure supply (supply + 1) (supply + 2)
            (cpsCompile fn ((supply + 1) :: supply :: vars) (supply + 3)
              (fun value _ => .jump (.var (supply + 2)) value)) env
          have fresh : supply ∉ vars := by
            intro member
            have := variables supply member
            omega
          have bodyBackward : CPSFailureBackward fuel (.cons (.recClosure fn sourceEnv) sourceEnv)
              (supply :: vars) context continuation (.restore sourceEnv :: kont) := by
            intro n hn e s a v t rel ns vs ctx atomValue relValue run
            apply fstep_not_diverging
              (.restore (.cons (.recClosure fn sourceEnv) sourceEnv) sourceEnv kont v)
            exact backward n (by omega) e s a v t
              (fEnvCPSRel_dropHead (.recClosure fn sourceEnv) sourceEnv e supply vars rel fresh)
              ns (fun name member => vs name (List.mem_cons_of_mem _ member))
              ctx atomValue relValue run
          apply fstep_not_diverging (.letRec sourceEnv kont fn body)
          exact cpsCompile_failure_reflects (supply := supply + 3) fuel body (.restore sourceEnv :: kont)
            (fEnvCPSRel_bindRecClosure related fn supply fresh names variables)
            (cpsNamesBelow_bind names (by omega) target)
            (varsBelow_mono (varsBelow_cons vars supply variables) (by omega))
            (cpsAtomContextHolds_bind env context supply target names holds)
            bodyBackward (by simpa [cpsCompile, evalCPSResult, target] using runs)
  | add left right =>
      let rightK := fun leftAtom rightAtom nextSupply =>
        CPSExpr.letAdd nextSupply leftAtom rightAtom
          (continuation (.var nextSupply) (nextSupply + 1))
      let leftK := fun leftAtom nextSupply =>
        cpsGuard leftAtom (cpsCompile right vars nextSupply (rightK leftAtom))
      have leftBackward : CPSFailureBackward fuel sourceEnv vars context leftK
          (.addLeft right sourceEnv :: kont) := by
        intro n hn e s a lv lt rel ns vs ctx atomLeft relatedLeft runLeft
        cases relatedLeft with
        | closure =>
            apply fnormal_not_diverging
            rintro ⟨next, step⟩
            cases step
        | recClosure =>
            apply fnormal_not_diverging
            rintro ⟨next, step⟩
            cases step
        | nat leftNumber =>
            cases n with
            | zero => simp [evalCPSResult] at runLeft
            | succ n =>
                have rightBackward : CPSFailureBackward n sourceEnv vars
                    ((a, .nat leftNumber) :: context) (rightK a) (.addRight leftNumber :: kont) := by
                  intro m hm re rs ra rv rt rr rn rvs rc atomRight relatedRight runRight
                  cases relatedRight with
                  | closure =>
                      apply fnormal_not_diverging
                      rintro ⟨next, step⟩
                      cases step
                  | recClosure =>
                      apply fnormal_not_diverging
                      rintro ⟨next, step⟩
                      cases step
                  | nat rightNumber =>
                      have savedLeft := rc a (.nat leftNumber) (by simp)
                      cases m with
                      | zero => simp [evalCPSResult] at runRight
                      | succ m =>
                          have fresh : rs ∉ vars := by
                            intro member
                            have := rvs rs member
                            omega
                          apply fstep_not_diverging (.addRight sourceEnv kont leftNumber rightNumber)
                          apply backward m (by omega)
                            (.bind rs (.nat (leftNumber + rightNumber)) re)
                            (rs + 1) (.var rs) (.nat (leftNumber + rightNumber))
                            (.nat (leftNumber + rightNumber))
                            (.skip sourceEnv re rs (.nat (leftNumber + rightNumber)) vars fresh rr)
                            (cpsNamesBelow_bind rn (by omega) _)
                            (varsBelow_mono rvs (by omega))
                            (cpsAtomContextHolds_bind re context rs _ rn (cpsAtomContextHolds_tail rc))
                          · simp [cpsAtomValue, cpsLookup]
                          · exact .nat _
                          · simpa only [rightK, evalCPSResult, savedLeft, atomRight] using runRight
                apply fstep_not_diverging (.addLeft sourceEnv sourceEnv kont right leftNumber)
                exact cpsCompile_failure_reflects n right (.addRight leftNumber :: kont)
                  rel ns vs (cpsAtomContextHolds_cons ctx atomLeft) rightBackward
                  (by simpa only [leftK, evalCPSResult_guard_nat atomLeft] using runLeft)
      apply fstep_not_diverging (.add sourceEnv kont left right)
      exact cpsCompile_failure_reflects fuel left (.addLeft right sourceEnv :: kont)
        related names variables holds leftBackward
        (by simpa [cpsCompile, leftK, rightK] using runs)
  | ifZero test yes no =>
      let testK := fun atom nextSupply => CPSExpr.branchZero atom
        (cpsCompile yes vars nextSupply continuation)
        (cpsCompile no vars nextSupply continuation)
      have testBackward : CPSFailureBackward fuel sourceEnv vars context testK
          (.branch yes no sourceEnv :: kont) := by
        intro n hn e s a v t rel ns vs ctx atomEval valueRel execution
        cases valueRel with
        | closure =>
            apply fnormal_not_diverging
            rintro ⟨next, step⟩
            cases step
        | recClosure =>
            apply fnormal_not_diverging
            rintro ⟨next, step⟩
            cases step
        | nat value =>
            cases n with
            | zero => simp [evalCPSResult] at execution
            | succ n =>
                have smallerBackward : CPSFailureBackward n sourceEnv vars context continuation kont := by
                  intro m hm te ts ta sv tv tr tn tvars tc av vr run
                  exact backward m (by omega) te ts ta sv tv tr tn tvars tc av vr run
                cases value with
                | zero =>
                    apply fstep_not_diverging (.branchFalse sourceEnv sourceEnv kont yes no)
                    exact cpsCompile_failure_reflects n yes kont rel ns vs ctx smallerBackward
                      (by simpa [testK, evalCPSResult, atomEval] using execution)
                | succ value =>
                    apply fstep_not_diverging
                      (.branchTrue sourceEnv sourceEnv kont yes no (value + 1) (by omega))
                    exact cpsCompile_failure_reflects n no kont rel ns vs ctx smallerBackward
                      (by simpa [testK, evalCPSResult, atomEval] using execution)
      apply fstep_not_diverging (.branchZero sourceEnv kont test yes no)
      exact cpsCompile_failure_reflects fuel test (.branch yes no sourceEnv :: kont)
        related names variables holds testBackward (by simpa [cpsCompile, testK] using runs)
  | app fn arg =>
      let argK := fun fnAtom argAtom nextSupply => CPSExpr.letCont nextSupply
        (nextSupply + 1) (continuation (.var (nextSupply + 1)) (nextSupply + 2))
        (.apply fnAtom argAtom (.var nextSupply))
      let fnK := fun fnAtom nextSupply => cpsCompile arg vars nextSupply (argK fnAtom)
      have fnBackward : CPSFailureBackward fuel sourceEnv vars context fnK
          (.appFunction arg sourceEnv :: kont) := by
        intro n hn e s a fv ft rel ns vs ctx fnAtom fnRelation fnRun
        have argBackward : CPSFailureBackward n sourceEnv vars ((a, ft) :: context) (argK a)
            (.appArgument fv sourceEnv :: kont) := by
          intro m hm re rs ra av targetArg rr rn rvs rc argAtom argRelation argRun
          cases m with
          | zero => simp [evalCPSResult] at argRun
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
              have applicationRun : evalCPSResult m (.bind rs targetKont re)
                  (.apply a ra (.var rs)) = .stuck := by
                simpa [argK, evalCPSResult, targetKont] using argRun
              cases m with
              | zero => simp [evalCPSResult] at applicationRun
              | succ remaining =>
                  cases fnRelation with
                  | nat value =>
                      apply fnormal_not_diverging
                      rintro ⟨next, step⟩
                      cases step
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
                      have bodyBackward := cpsFailureBackward_jump (callSource := .cons av captured)
                        (callVars := argName :: capturedVars) backward rr rn rvs
                        (cpsAtomContextHolds_tail rc)
                        (show remaining ≤ fuel by omega) kontName
                      have bodyStops := cpsCompile_failure_reflects remaining body (.restore sourceEnv :: kont)
                        callRelated callNames callVariables callContext bodyBackward
                        (by simpa [evalCPSResult, functionFound, argumentFound, kontFound] using applicationRun)
                      exact fstep_not_diverging (.appClosure sourceEnv sourceEnv kont body captured av) bodyStops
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
                      have bodyBackward := cpsFailureBackward_jump
                        (callSource := .cons av (.cons (.recClosure body captured) captured))
                        (callVars := argName :: fnName :: capturedVars) backward rr rn rvs
                        (cpsAtomContextHolds_tail rc)
                        (show remaining ≤ fuel by omega) kontName
                      have bodyStops := cpsCompile_failure_reflects remaining body (.restore sourceEnv :: kont)
                        callRelated callNames callVariables callContext bodyBackward
                        (by simpa [evalCPSResult, functionFound, argumentFound, kontFound] using applicationRun)
                      exact fstep_not_diverging (.appRecClosure sourceEnv sourceEnv kont body captured av) bodyStops
        apply fstep_not_diverging (.appFunction sourceEnv sourceEnv kont arg fv)
        exact cpsCompile_failure_reflects n arg (.appArgument fv sourceEnv :: kont) rel ns vs
          (cpsAtomContextHolds_cons ctx fnAtom) argBackward (by simpa [fnK] using fnRun)
      apply fstep_not_diverging (.app sourceEnv kont fn arg)
      exact cpsCompile_failure_reflects fuel fn (.appFunction arg sourceEnv :: kont)
        related names variables holds fnBackward (by simpa [cpsCompile, fnK, argK] using runs)
termination_by (fuel, sizeOf expr)
decreasing_by
  all_goals simp_wf
  all_goals first | subst expr | skip
  all_goals simp only [Prod.lex_def, FExpr.add.sizeOf_spec, FExpr.letE.sizeOf_spec,
    FExpr.ifZero.sizeOf_spec, FExpr.app.sizeOf_spec, FExpr.letRec.sizeOf_spec]
  all_goals try simp only [Nat.lt_irrefl, false_or, true_and]
  all_goals omega


theorem cpsTransform_source_divergence_not_stuck
    (diverges : FDiverges ⟨.eval expr, .nil, []⟩) :
    ¬ CPSStuck .nil (cpsTransform expr) := by
  rintro ⟨fuel, runs⟩
  have backward : CPSFailureBackward fuel .nil [] [] (fun atom _ => .jump .halt atom) [] := by
    intro n hn e s a sv tv rel ns vs ctx av vr run
    have halt : cpsAtomValue e .halt = some .halt := rfl
    cases n <;> simp only [evalCPSResult, halt, av] at run <;> cases run
  exact cpsCompile_failure_reflects fuel expr [] (.nil .nil) (.nil 0)
    (by intro name member; simp at member)
    (by intro atom value member; simp at member)
    backward runs diverges

theorem cpsTransform_divergence_preservation
    (diverges : FDiverges ⟨.eval expr, .nil, []⟩) :
    CPSDiverges .nil (cpsTransform expr) := by
  apply (cpsDiverges_iff_noResult_and_not_stuck _ _).mpr
  exact ⟨(cpsNeverReturns_iff_noBigEval _ _).mp
    (cpsTransform_source_divergence_neverReturns diverges),
    cpsTransform_source_divergence_not_stuck diverges⟩

theorem fstep_trace (step : FStep first next) (trace : FTrace count next) :
    FTrace (count + 1) first := ⟨next, step, trace⟩

theorem cpsDiverges_step
    (step : ∀ fuel, evalCPSResult (fuel + 1) env expr = evalCPSResult fuel nextEnv nextExpr) :
    CPSDiverges env expr ↔ CPSDiverges nextEnv nextExpr := by
  constructor
  · intro diverges fuel
    rw [← step fuel]
    exact diverges (fuel + 1)
  · intro diverges fuel
    cases fuel with
    | zero => rfl
    | succ fuel => rw [step]; exact diverges fuel

def CPSContinuationTraces (bound : Nat) (sourceEnv : FEnv) (vars : List Nat)
    (context : List (CPSAtom × CPSValue))
    (continuation : CPSAtom → Nat → CPSExpr) (kont : List FFrame) : Prop :=
  ∀ count, count ≤ bound → ∀ env supply atom sourceValue targetValue,
    FEnvCPSRel sourceEnv env vars → CPSNamesBelow env supply →
    varsBelow vars supply → CPSAtomContextHolds env context →
    cpsAtomValue env atom = some targetValue → CPSValueRel sourceValue targetValue →
    CPSDiverges env (continuation atom supply) →
    FTrace count ⟨.ret sourceValue, sourceEnv, kont⟩

theorem cpsContinuationTraces_jump
    (forward : CPSContinuationTraces bound caller vars context continuation kont)
    (related : FEnvCPSRel caller captured vars)
    (names : CPSNamesBelow captured supply) (variables : varsBelow vars supply)
    (holds : CPSAtomContextHolds captured context) (enough : inner ≤ bound)
    (kontName : Nat) :
    CPSContinuationTraces inner callSource callVars
      [(.var kontName, .continuation (supply + 1)
        (continuation (.var (supply + 1)) (supply + 2)) captured)]
      (fun atom _ => .jump (.var kontName) atom) (.restore caller :: kont) := by
  intro n hn e s a v t rel ns vs ctx av vr run
  have targetKont := ctx (.var kontName)
    (.continuation (supply + 1)
      (continuation (.var (supply + 1)) (supply + 2)) captured) (by simp)
  cases n with
  | zero => trivial
  | succ n =>
      have fresh : supply + 1 ∉ vars := by
        intro member
        have := variables (supply + 1) member
        omega
      apply fstep_trace (.restore callSource caller kont v)
      apply forward n (by omega) (.bind (supply + 1) t captured) (supply + 2)
        (.var (supply + 1)) v t
        (.skip caller captured (supply + 1) t vars fresh related)
        (cpsNamesBelow_bind (cpsNamesBelow_mono names (by omega)) (by omega) t)
        (varsBelow_mono variables (by omega))
        (cpsAtomContextHolds_bind captured context (supply + 1) t
          (cpsNamesBelow_mono names (by omega)) holds)
      · simp [cpsAtomValue, cpsLookup]
      · exact vr
      · exact (cpsDiverges_step (fun fuel => by simp [evalCPSResult, targetKont, av])).mp run

theorem cpsCompile_divergence_traces (count : Nat) (expr : FExpr) (kont : List FFrame)
    (related : FEnvCPSRel sourceEnv env vars)
    (names : CPSNamesBelow env supply) (variables : varsBelow vars supply)
    (holds : CPSAtomContextHolds env context)
    (forward : CPSContinuationTraces count sourceEnv vars context continuation kont)
    (diverges : CPSDiverges env (cpsCompile expr vars supply continuation)) :
    FTrace count ⟨.eval expr, sourceEnv, kont⟩ := by
  cases count with
  | zero => trivial
  | succ count =>
    cases expr with
    | int value =>
        apply fstep_trace (.int sourceEnv kont value)
        exact forward count (by omega) env supply (.int value) (.nat value) (.nat value)
          related names variables holds rfl (.nat value) diverges
    | var index =>
        cases indexed : vars[index]? with
        | none =>
            have stopped : CPSStuck env (cpsCompile (.var index) vars supply continuation) :=
              cpsCompile_unbound_stuck indexed env supply continuation
            exact False.elim (cpsDiverges_not_stuck diverges stopped)
        | some name =>
            obtain ⟨value, target, found, lookup, relation⟩ :=
              fEnvCPSRel_lookup_reflects related indexed
            apply fstep_trace (.var sourceEnv kont index value found)
            exact forward count (by omega) env supply (.var name) value target related names
              variables holds lookup relation (by simpa [cpsCompile, indexed] using diverges)
    | lam body =>
        let target := CPSValue.closure (supply + 1) (supply + 2)
          (cpsCompile body ((supply + 1) :: vars) (supply + 3)
            (fun value _ => .jump (.var (supply + 2)) value)) env
        have fresh : supply ∉ vars := by
          intro member
          have := variables supply member
          omega
        apply fstep_trace (.lam sourceEnv kont body)
        apply forward count (by omega) (.bind supply target env) (supply + 3)
          (.var supply) (.closure body sourceEnv) target
          (.skip sourceEnv env supply target vars fresh related)
          (cpsNamesBelow_bind names (by omega) target)
          (varsBelow_mono variables (by omega))
          (cpsAtomContextHolds_bind env context supply target names holds)
        · simp [cpsAtomValue, cpsLookup]
        · exact cps_lambda_value_rel related body supply names variables
        · exact (cpsDiverges_step (fun fuel => by rfl)).mp diverges
    | letE bound body =>
        let next := fun atom nextSupply => CPSExpr.letVal nextSupply atom
          (cpsCompile body (nextSupply :: vars) (nextSupply + 1) continuation)
        have nextForward : CPSContinuationTraces count sourceEnv vars context next
            (.bindBody body sourceEnv :: kont) := by
          intro remaining enough targetEnv nextSupply atom value targetValue
            relation nextNames nextVariables nextHolds atomEval valueRel execution
          cases remaining with
          | zero => trivial
          | succ remaining =>
              have fresh : nextSupply ∉ vars := by
                intro member
                have := nextVariables nextSupply member
                omega
              have bodyForward : CPSContinuationTraces remaining (.cons value sourceEnv)
                  (nextSupply :: vars) context continuation (.restore sourceEnv :: kont) := by
                intro n hn e s a v t rel ns vs ctx atomValue relValue run
                cases n with
                | zero => trivial
                | succ n =>
                    apply fstep_trace (.restore (.cons value sourceEnv) sourceEnv kont v)
                    exact forward n (by omega) e s a v t
                      (fEnvCPSRel_dropHead value sourceEnv e nextSupply vars rel fresh)
                      ns (fun name member => vs name (List.mem_cons_of_mem _ member))
                      ctx atomValue relValue run
              apply fstep_trace (.bindBody sourceEnv sourceEnv kont body value)
              exact cpsCompile_divergence_traces remaining body (.restore sourceEnv :: kont)
                (fEnvCPSRel_bindValue relation valueRel fresh)
                (cpsNamesBelow_bind nextNames (by omega) targetValue)
                (varsBelow_cons vars nextSupply nextVariables)
                (cpsAtomContextHolds_bind targetEnv context nextSupply targetValue nextNames nextHolds)
                bodyForward ((cpsDiverges_step
                  (fun fuel => by simp only [next, evalCPSResult, atomEval])).mp execution)
        apply fstep_trace (.letE sourceEnv kont bound body)
        exact cpsCompile_divergence_traces count bound (.bindBody body sourceEnv :: kont)
          related names variables holds nextForward (by simpa [cpsCompile, next] using diverges)
    | letRec fn body =>
        let target := CPSValue.recClosure supply (supply + 1) (supply + 2)
          (cpsCompile fn ((supply + 1) :: supply :: vars) (supply + 3)
            (fun value _ => .jump (.var (supply + 2)) value)) env
        have fresh : supply ∉ vars := by
          intro member
          have := variables supply member
          omega
        have bodyForward : CPSContinuationTraces count (.cons (.recClosure fn sourceEnv) sourceEnv)
            (supply :: vars) context continuation (.restore sourceEnv :: kont) := by
          intro n hn e s a v t rel ns vs ctx atomValue relValue run
          cases n with
          | zero => trivial
          | succ n =>
              apply fstep_trace (.restore (.cons (.recClosure fn sourceEnv) sourceEnv) sourceEnv kont v)
              exact forward n (by omega) e s a v t
                (fEnvCPSRel_dropHead (.recClosure fn sourceEnv) sourceEnv e supply vars rel fresh)
                ns (fun name member => vs name (List.mem_cons_of_mem _ member))
                ctx atomValue relValue run
        apply fstep_trace (.letRec sourceEnv kont fn body)
        exact cpsCompile_divergence_traces (supply := supply + 3) count body (.restore sourceEnv :: kont)
          (fEnvCPSRel_bindRecClosure related fn supply fresh names variables)
          (cpsNamesBelow_bind names (by omega) target)
          (varsBelow_mono (varsBelow_cons vars supply variables) (by omega))
          (cpsAtomContextHolds_bind env context supply target names holds)
          bodyForward ((cpsDiverges_step (fun fuel => by rfl)).mp diverges)
    | add left right =>
        let rightK := fun leftAtom rightAtom nextSupply =>
          CPSExpr.letAdd nextSupply leftAtom rightAtom
            (continuation (.var nextSupply) (nextSupply + 1))
        let leftK := fun leftAtom nextSupply =>
          cpsGuard leftAtom (cpsCompile right vars nextSupply (rightK leftAtom))
        have leftForward : CPSContinuationTraces count sourceEnv vars context leftK
            (.addLeft right sourceEnv :: kont) := by
          intro n hn e s a lv lt rel ns vs ctx atomLeft relatedLeft runLeft
          cases n with
          | zero => trivial
          | succ n =>
            cases relatedLeft with
            | closure =>
                exact False.elim (cpsDiverges_not_stuck runLeft
                  ⟨1, by simp [leftK, cpsGuard, evalCPSResult, atomLeft]⟩)
            | recClosure =>
                exact False.elim (cpsDiverges_not_stuck runLeft
                  ⟨1, by simp [leftK, cpsGuard, evalCPSResult, atomLeft]⟩)
            | nat leftNumber =>
                have rightForward : CPSContinuationTraces n sourceEnv vars
                    ((a, .nat leftNumber) :: context) (rightK a) (.addRight leftNumber :: kont) := by
                  intro m hm re rs ra rv rt rr rn rvs rc atomRight relatedRight runRight
                  have savedLeft := rc a (.nat leftNumber) (by simp)
                  cases m with
                  | zero => trivial
                  | succ m =>
                    cases relatedRight with
                    | closure =>
                        exact False.elim (cpsDiverges_not_stuck runRight
                          ⟨1, by simp [rightK, evalCPSResult, savedLeft, atomRight]⟩)
                    | recClosure =>
                        exact False.elim (cpsDiverges_not_stuck runRight
                          ⟨1, by simp [rightK, evalCPSResult, savedLeft, atomRight]⟩)
                    | nat rightNumber =>
                        have fresh : rs ∉ vars := by
                          intro member
                          have := rvs rs member
                          omega
                        apply fstep_trace (.addRight sourceEnv kont leftNumber rightNumber)
                        apply forward m (by omega)
                          (.bind rs (.nat (leftNumber + rightNumber)) re)
                          (rs + 1) (.var rs) (.nat (leftNumber + rightNumber))
                          (.nat (leftNumber + rightNumber))
                          (.skip sourceEnv re rs (.nat (leftNumber + rightNumber)) vars fresh rr)
                          (cpsNamesBelow_bind rn (by omega) _)
                          (varsBelow_mono rvs (by omega))
                          (cpsAtomContextHolds_bind re context rs _ rn (cpsAtomContextHolds_tail rc))
                        · simp [cpsAtomValue, cpsLookup]
                        · exact .nat _
                        · exact (cpsDiverges_step (fun fuel => by
                            simp only [rightK, evalCPSResult, savedLeft, atomRight])).mp runRight
                apply fstep_trace (.addLeft sourceEnv sourceEnv kont right leftNumber)
                exact cpsCompile_divergence_traces n right (.addRight leftNumber :: kont)
                  rel ns vs (cpsAtomContextHolds_cons ctx atomLeft) rightForward
                  ((cpsDiverges_step (fun fuel => by
                    simpa only [leftK] using (evalCPSResult_guard_nat (fuel := fuel) atomLeft))).mp runLeft)
        apply fstep_trace (.add sourceEnv kont left right)
        exact cpsCompile_divergence_traces count left (.addLeft right sourceEnv :: kont)
          related names variables holds leftForward
          (by simpa [cpsCompile, leftK, rightK] using diverges)
    | ifZero test yes no =>
        let testK := fun atom nextSupply => CPSExpr.branchZero atom
          (cpsCompile yes vars nextSupply continuation)
          (cpsCompile no vars nextSupply continuation)
        have testForward : CPSContinuationTraces count sourceEnv vars context testK
            (.branch yes no sourceEnv :: kont) := by
          intro n hn e s a v t rel ns vs ctx atomEval valueRel execution
          cases n with
          | zero => trivial
          | succ n =>
            cases valueRel with
            | closure =>
                exact False.elim (cpsDiverges_not_stuck execution
                  ⟨1, by simp [testK, evalCPSResult, atomEval]⟩)
            | recClosure =>
                exact False.elim (cpsDiverges_not_stuck execution
                  ⟨1, by simp [testK, evalCPSResult, atomEval]⟩)
            | nat value =>
                have smallerForward : CPSContinuationTraces n sourceEnv vars context continuation kont := by
                  intro m hm te ts ta sv tv tr tn tvars tc av vr run
                  exact forward m (by omega) te ts ta sv tv tr tn tvars tc av vr run
                cases value with
                | zero =>
                    apply fstep_trace (.branchFalse sourceEnv sourceEnv kont yes no)
                    exact cpsCompile_divergence_traces n yes kont rel ns vs ctx smallerForward
                      ((cpsDiverges_step (fun fuel => by
                        simp only [testK, evalCPSResult, atomEval])).mp execution)
                | succ value =>
                    apply fstep_trace
                      (.branchTrue sourceEnv sourceEnv kont yes no (value + 1) (by omega))
                    exact cpsCompile_divergence_traces n no kont rel ns vs ctx smallerForward
                      ((cpsDiverges_step (fun fuel => by
                        simp only [testK, evalCPSResult, atomEval])).mp execution)
        apply fstep_trace (.branchZero sourceEnv kont test yes no)
        exact cpsCompile_divergence_traces count test (.branch yes no sourceEnv :: kont)
          related names variables holds testForward (by simpa [cpsCompile, testK] using diverges)
    | app fn arg =>
        let argK := fun fnAtom argAtom nextSupply => CPSExpr.letCont nextSupply
          (nextSupply + 1) (continuation (.var (nextSupply + 1)) (nextSupply + 2))
          (.apply fnAtom argAtom (.var nextSupply))
        let fnK := fun fnAtom nextSupply => cpsCompile arg vars nextSupply (argK fnAtom)
        have fnForward : CPSContinuationTraces count sourceEnv vars context fnK
            (.appFunction arg sourceEnv :: kont) := by
          intro n hn e s a fv ft rel ns vs ctx fnAtom fnRelation fnRun
          cases n with
          | zero => trivial
          | succ n =>
            have argForward : CPSContinuationTraces n sourceEnv vars ((a, ft) :: context) (argK a)
                (.appArgument fv sourceEnv :: kont) := by
              intro m hm re rs ra av targetArg rr rn rvs rc argAtom argRelation argRun
              cases m with
              | zero => trivial
              | succ remaining =>
                  let targetKont := CPSValue.continuation (rs + 1)
                    (continuation (.var (rs + 1)) (rs + 2)) re
                  have extendedContext := cpsAtomContextHolds_bind re
                    ((ra, targetArg) :: (a, ft) :: context) rs targetKont rn
                    (cpsAtomContextHolds_cons rc argAtom)
                  have functionFound := extendedContext a ft (by simp)
                  have argumentFound := extendedContext ra targetArg (by simp)
                  have kontFound : cpsAtomValue (.bind rs targetKont re) (.var rs) = some targetKont := by
                    simp [cpsAtomValue, cpsLookup]
                  have applicationRun : CPSDiverges (.bind rs targetKont re)
                      (.apply a ra (.var rs)) :=
                    (cpsDiverges_step (fun fuel => by rfl)).mp argRun
                  cases fnRelation with
                  | nat value =>
                      exact False.elim (cpsDiverges_not_stuck applicationRun
                        ⟨1, by simp [evalCPSResult, functionFound, argumentFound]⟩)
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
                      have bodyForward := cpsContinuationTraces_jump (callSource := .cons av captured)
                        (callVars := argName :: capturedVars) forward rr rn rvs
                        (cpsAtomContextHolds_tail rc)
                        (show remaining ≤ count + 1 by omega) kontName
                      have bodyTrace := cpsCompile_divergence_traces remaining body (.restore sourceEnv :: kont)
                        callRelated callNames callVariables callContext bodyForward
                        ((cpsDiverges_step (fun fuel => by
                          simp only [evalCPSResult, functionFound, argumentFound, kontFound])).mp applicationRun)
                      exact fstep_trace (.appClosure sourceEnv sourceEnv kont body captured av) bodyTrace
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
                      have bodyForward := cpsContinuationTraces_jump
                        (callSource := .cons av (.cons (.recClosure body captured) captured))
                        (callVars := argName :: fnName :: capturedVars) forward rr rn rvs
                        (cpsAtomContextHolds_tail rc)
                        (show remaining ≤ count + 1 by omega) kontName
                      have bodyTrace := cpsCompile_divergence_traces remaining body (.restore sourceEnv :: kont)
                        callRelated callNames callVariables callContext bodyForward
                        ((cpsDiverges_step (fun fuel => by
                          simp only [evalCPSResult, functionFound, argumentFound, kontFound])).mp applicationRun)
                      exact fstep_trace (.appRecClosure sourceEnv sourceEnv kont body captured av) bodyTrace
            apply fstep_trace (.appFunction sourceEnv sourceEnv kont arg fv)
            exact cpsCompile_divergence_traces n arg (.appArgument fv sourceEnv :: kont) rel ns vs
              (cpsAtomContextHolds_cons ctx fnAtom) argForward (by simpa [fnK] using fnRun)
        apply fstep_trace (.app sourceEnv kont fn arg)
        exact cpsCompile_divergence_traces count fn (.appFunction arg sourceEnv :: kont)
          related names variables holds fnForward (by simpa [cpsCompile, fnK, argK] using diverges)
termination_by count
decreasing_by all_goals omega


theorem cpsTransform_divergence_reflection
    (diverges : CPSDiverges .nil (cpsTransform expr)) :
    FDiverges ⟨.eval expr, .nil, []⟩ := by
  intro count
  have forward : CPSContinuationTraces count .nil [] [] (fun atom _ => .jump .halt atom) [] := by
    intro n hn e s a sv tv rel ns vs ctx av vr run
    have halt : cpsAtomValue e .halt = some .halt := rfl
    have impossible := run 1
    simp only [evalCPSResult, halt, av] at impossible
    cases impossible
  exact cpsCompile_divergence_traces count expr [] (.nil .nil) (.nil 0)
    (by intro name member; simp at member)
    (by intro atom value member; simp at member)
    forward diverges

theorem cpsTransform_divergence_iff (expr : FExpr) :
    FDiverges ⟨.eval expr, .nil, []⟩ ↔ CPSDiverges .nil (cpsTransform expr) :=
  ⟨cpsTransform_divergence_preservation, cpsTransform_divergence_reflection⟩


theorem cpsStuck_iff_no_result_and_not_diverging (env : CPSEnv) (expr : CPSExpr) :
    CPSStuck env expr ↔ (¬ ∃ value, CPSBigEval env expr value) ∧ ¬ CPSDiverges env expr := by
  classical
  constructor
  · intro stuck
    exact ⟨(cpsNeverReturns_iff_noBigEval env expr).mp (cpsStuck_neverReturns stuck),
      fun diverges => cpsDiverges_not_stuck diverges stuck⟩
  · rintro ⟨noResult, notDiverging⟩
    apply Classical.byContradiction
    intro notStuck
    exact notDiverging ((cpsDiverges_iff_noResult_and_not_stuck env expr).mpr ⟨noResult, notStuck⟩)

theorem cpsTransform_stuck_iff (expr : FExpr) :
    FStuck ⟨.eval expr, .nil, []⟩ ↔ CPSStuck .nil (cpsTransform expr) := by
  rw [fstuck_iff_no_result_and_not_diverging, cpsStuck_iff_no_result_and_not_diverging,
    cpsTransform_termination_iff, cpsTransform_divergence_iff]

end Continuance
