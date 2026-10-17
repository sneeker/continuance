# Continuance

Continuance is a Lean 4 development of source and continuation semantics with
de Bruijn syntax, closures and recursive functions.

The source and target machines have explicit operational semantics, and their
simulation proves preservation and reflection of results, machine termination
and divergence for the structural translation across the extended language.

The CPS compiler emits explicit continuations, and its big step semantics is
equivalent to evaluation with a fuel bound. A continuation aware relation proves
that every terminating source derivation translates to a target derivation with
a related result, including arbitrary nested applications, captured closures
and recursive calls whose bodies make further calls. The fuel evaluator therefore
terminates on every translated source computation that terminates, and never
returns at any fuel bound exactly when its big step semantics has no result.
Successful fuel evaluations remain unchanged at every larger fuel bound, and
the big step semantics has at most one result for each environment and expression.
A refined evaluator distinguishes exhausted fuel from stuck execution and returned
values while erasing to the original evaluator. Its proofs separate computations
that exhaust every fuel bound from those that eventually become stuck, and
characterise absence of a result as exactly one of these cases. Invalid source
indices compile to stuck execution rather than aliasing an existing target name.
A backwards continuation relation proves termination reflection for arbitrary
nested applications and recursive calls. Every returned target value therefore
has a related source value, and source evaluation exists exactly when CPS
evaluation exists for the translated closed program.

The compiler checks that the left operand of addition is numeric before
running the right operand, matching the point where the source machine can
become stuck. The former closure plus recursive loop counterexample is now
proved stuck in CPS as well as unable to diverge in either machine.
Source machine steps are deterministic, and finite machine termination is
equivalent to big step evaluation. The CPS compiler preserves and reflects
divergence for every closed source program, including programs with arbitrary
nested applications and recursive calls. The proof separates divergence from
stuck execution through failed target runs in one direction and source traces
of every finite length in the other. Stuckness is also preserved and reflected,
so source and compiled programs agree on all three operational outcomes without
a typing or safety assumption.

![Source translation and simulation overview](continuance.svg)

Run `lake build Continuance` to check all proofs and executable examples.
