import Continuance.Environment

namespace Continuance

inductive Expr where
  | var : Nat → Expr
  | int : Nat → Expr
  | add : Expr → Expr → Expr
  | letE : Expr → Expr → Expr
  | ifZero : Expr → Expr → Expr → Expr
  deriving Repr, DecidableEq

inductive TExpr where
  | var : Nat → TExpr
  | int : Nat → TExpr
  | primAdd : TExpr → TExpr → TExpr
  | bind : TExpr → TExpr → TExpr
  | branchZero : TExpr → TExpr → TExpr → TExpr
  deriving Repr, DecidableEq

def translate : Expr → TExpr
  | .var index => .var index
  | .int value => .int value
  | .add left right => .primAdd (translate left) (translate right)
  | .letE bound body => .bind (translate bound) (translate body)
  | .ifZero test yes no =>
      .branchZero (translate test) (translate yes) (translate no)

def untranslate : TExpr → Expr
  | .var index => .var index
  | .int value => .int value
  | .primAdd left right => .add (untranslate left) (untranslate right)
  | .bind bound body => .letE (untranslate bound) (untranslate body)
  | .branchZero test yes no =>
      .ifZero (untranslate test) (untranslate yes) (untranslate no)

@[simp] theorem untranslate_translate (expr : Expr) :
    untranslate (translate expr) = expr := by
  induction expr <;> simp [translate, untranslate, *]

@[simp] theorem translate_untranslate (expr : TExpr) :
    translate (untranslate expr) = expr := by
  induction expr <;> simp [translate, untranslate, *]

end Continuance
