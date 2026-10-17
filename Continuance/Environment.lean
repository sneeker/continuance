namespace Continuance

abbrev Env := List Nat

def lookup : Env → Nat → Option Nat
  | [], _ => none
  | value :: _, 0 => some value
  | _ :: rest, index + 1 => lookup rest index

@[simp] theorem lookup_zero_cons (value : Nat) (env : Env) :
    lookup (value :: env) 0 = some value := rfl

@[simp] theorem lookup_succ_cons (value : Nat) (env : Env) (index : Nat) :
    lookup (value :: env) (index + 1) = lookup env index := rfl

end Continuance
