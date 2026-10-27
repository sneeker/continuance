import Continuance.Compiler

namespace Continuance

def renameAtom (rename : Nat → Nat) : CPSAtom → CPSAtom
  | .var name => .var (rename name)
  | .int value => .int value
  | .halt => .halt

def renameCPS (rename : Nat → Nat) : CPSExpr → CPSExpr
  | .jump kont value => .jump (renameAtom rename kont) (renameAtom rename value)
  | .letVal name atom body => .letVal (rename name) (renameAtom rename atom) (renameCPS rename body)
  | .letAdd name left right body =>
      .letAdd (rename name) (renameAtom rename left) (renameAtom rename right) (renameCPS rename body)
  | .branchZero test yes no =>
      .branchZero (renameAtom rename test) (renameCPS rename yes) (renameCPS rename no)
  | .letFun name argument kont body next =>
      .letFun (rename name) (rename argument) (rename kont) (renameCPS rename body) (renameCPS rename next)
  | .letRecFun name argument kont body next =>
      .letRecFun (rename name) (rename argument) (rename kont) (renameCPS rename body) (renameCPS rename next)
  | .apply fn argument kont =>
      .apply (renameAtom rename fn) (renameAtom rename argument) (renameAtom rename kont)
  | .letCont name parameter body next =>
      .letCont (rename name) (rename parameter) (renameCPS rename body) (renameCPS rename next)

mutual
  def renameValue (rename : Nat → Nat) : CPSValue → CPSValue
    | .nat value => .nat value
    | .closure argument kont body env =>
        .closure (rename argument) (rename kont) (renameCPS rename body) (renameEnv rename env)
    | .recClosure name argument kont body env =>
        .recClosure (rename name) (rename argument) (rename kont) (renameCPS rename body) (renameEnv rename env)
    | .continuation parameter body env =>
        .continuation (rename parameter) (renameCPS rename body) (renameEnv rename env)
    | .halt => .halt

  def renameEnv (rename : Nat → Nat) : CPSEnv → CPSEnv
    | .nil => .nil
    | .bind name value rest => .bind (rename name) (renameValue rename value) (renameEnv rename rest)
end

theorem cpsLookup_rename (injective : Function.Injective rename) (env : CPSEnv) (name : Nat) :
    cpsLookup (renameEnv rename env) (rename name) = (cpsLookup env name).map (renameValue rename) := by
  cases env with
  | nil => rfl
  | bind key value rest =>
      have ih := cpsLookup_rename injective rest name
      simp only [renameEnv, cpsLookup]
      by_cases equal : key = name
      · subst key; simp
      · have distinct : rename key ≠ rename name := fun h => equal (injective h)
        simpa [equal, distinct] using ih

theorem cpsAtomValue_rename (injective : Function.Injective rename) (env : CPSEnv) (atom : CPSAtom) :
    cpsAtomValue (renameEnv rename env) (renameAtom rename atom) =
      (cpsAtomValue env atom).map (renameValue rename) := by
  cases atom <;> simp [cpsAtomValue, renameAtom, renameValue, cpsLookup_rename injective]

theorem evalCPS_rename (injective : Function.Injective rename) (fuel : Nat) (env : CPSEnv) (expr : CPSExpr) :
    evalCPS fuel (renameEnv rename env) (renameCPS rename expr) =
      (evalCPS fuel env expr).map (renameValue rename) := by
  induction fuel generalizing env expr with
  | zero => rfl
  | succ fuel ih =>
      cases expr with
      | jump kont atom =>
          cases found : cpsAtomValue env kont with
          | none => simp [renameCPS, evalCPS, cpsAtomValue_rename injective, found] <;> (symm; exact (ih _ _).symm)
          | some value =>
              cases value <;> cases evaluated : cpsAtomValue env atom <;>
                simp [renameCPS, evalCPS, cpsAtomValue_rename injective, found, evaluated,
                  renameValue] <;> (symm; exact (ih _ _).symm)
      | letVal name atom body =>
          cases found : cpsAtomValue env atom <;>
            simp [renameCPS, evalCPS, cpsAtomValue_rename injective, found] <;> (symm; exact (ih _ _).symm)
      | letAdd name left right body =>
          cases leftFound : cpsAtomValue env left with
          | none => simp [renameCPS, evalCPS, cpsAtomValue_rename injective, leftFound] <;> (symm; exact (ih _ _).symm)
          | some leftValue =>
              cases rightFound : cpsAtomValue env right with
              | none => cases leftValue <;> simp [renameCPS, evalCPS, cpsAtomValue_rename injective,
                  leftFound, rightFound, renameValue] <;> (symm; exact (ih _ _).symm)
              | some rightValue =>
                  cases leftValue <;> cases rightValue <;>
                    simp [renameCPS, evalCPS, cpsAtomValue_rename injective, leftFound, rightFound,
                      renameValue] <;> (symm; exact (ih _ _).symm)
      | branchZero test yes no =>
          cases found : cpsAtomValue env test with
          | none => simp [renameCPS, evalCPS, cpsAtomValue_rename injective, found] <;> (symm; exact (ih _ _).symm)
          | some value =>
              cases value with
              | nat number => cases number <;> simp [renameCPS, evalCPS, cpsAtomValue_rename injective,
                  found, renameValue] <;> (symm; exact (ih _ _).symm)
              | closure | recClosure | continuation | halt =>
                  simp [renameCPS, evalCPS, cpsAtomValue_rename injective, found, renameValue] <;> (symm; exact (ih _ _).symm)
      | letFun name argument kont body next => simp [renameCPS, evalCPS] <;> (symm; exact (ih _ _).symm)
      | letRecFun name argument kont body next => simp [renameCPS, evalCPS] <;> (symm; exact (ih _ _).symm)
      | letCont name parameter body next => simp [renameCPS, evalCPS] <;> (symm; exact (ih _ _).symm)
      | apply fn argument kont =>
          cases found : cpsAtomValue env fn with
          | none => simp [renameCPS, evalCPS, cpsAtomValue_rename injective, found] <;> (symm; exact (ih _ _).symm)
          | some value =>
              cases value <;> cases argFound : cpsAtomValue env argument <;>
                cases kontFound : cpsAtomValue env kont <;>
                simp [renameCPS, evalCPS, cpsAtomValue_rename injective, found, argFound, kontFound,
                  renameValue] <;> (symm; exact (ih _ _).symm)


end Continuance
