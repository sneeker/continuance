import Continuance.Compiler

namespace Continuance

def FExpr.scoped (depth : Nat) : FExpr → Bool
  | .var index => decide (index < depth)
  | .int _ => true
  | .add left right => left.scoped depth && right.scoped depth
  | .letE bound body => bound.scoped depth && body.scoped (depth + 1)
  | .ifZero test yes no => test.scoped depth && yes.scoped depth && no.scoped depth
  | .lam body => body.scoped (depth + 1)
  | .app fn arg => fn.scoped depth && arg.scoped depth
  | .letRec fn body => fn.scoped (depth + 2) && body.scoped (depth + 1)

def FTExpr.scoped (depth : Nat) (expr : FTExpr) : Bool :=
  (funtranslate expr).scoped depth

def CPSAtom.scoped (names : List Nat) : CPSAtom → Bool
  | .var name => names.contains name
  | .int _ | .halt => true

def CPSExpr.scoped (names : List Nat) : CPSExpr → Bool
  | .jump kont value => kont.scoped names && value.scoped names
  | .letVal name atom body => atom.scoped names && body.scoped (name :: names)
  | .letAdd name left right body =>
      left.scoped names && right.scoped names && body.scoped (name :: names)
  | .branchZero test yes no => test.scoped names && yes.scoped names && no.scoped names
  | .letFun name argument kont body next =>
      body.scoped (argument :: kont :: names) && next.scoped (name :: names)
  | .letRecFun name argument kont body next =>
      body.scoped (argument :: name :: kont :: names) && next.scoped (name :: names)
  | .apply fn arg kont => fn.scoped names && arg.scoped names && kont.scoped names
  | .letCont name parameter body next =>
      body.scoped (parameter :: names) && next.scoped (name :: names)

theorem ftranslate_scoped (expr : FExpr) (depth : Nat) :
    (ftranslate expr).scoped depth = expr.scoped depth := by
  simp [FTExpr.scoped]

theorem cpsAtom_scoped_mono (included : ∀ name ∈ names, name ∈ more)
    (valid : CPSAtom.scoped names atom = true) : CPSAtom.scoped more atom = true := by
  cases atom <;> simp_all [CPSAtom.scoped]

end Continuance
