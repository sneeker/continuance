# continuance

CPS compilation for a de Bruijn lambda calculus with closures and `letrec` in Lean 4. The compiled program returns a value exactly when the source does and it diverges or gets stuck exactly when the source does

The compiler is the one-pass transform from Danvy and Filinski's [Representing control: a study of the CPS transformation](https://doi.org/10.1017/S0960129500001535) (MSCS 1992). It takes the rest of the compilation as a Lean function so a value is handed straight to its use and a continuation only gets a name where a call needs one

`(λ. 0) 7` compiled and run on the CPS machine:

<p align="center"><img src="meta/cps.gif" alt="" width="860"></p>

```sh
lake build Continuance
```

The build checks that run as `identityCPS_result` by `rfl`. With the generated names 0 to 4 written `f x k j y` the output is:

```
letFun f (x, k) = jump k x
letCont j (y) = jump halt y
apply f 7 j
```

The call binds its return point `j` first and passes it in. The body of `f` hands `x` to whatever continuation it got

## Theorems

All three are about a closed program started in the empty environment:

```lean
theorem cpsTransform_termination_iff (expr : FExpr) :
    (∃ targetValue, CPSBigEval CPSEnv.nil (cpsTransform expr) targetValue) ↔
      ∃ sourceValue, FEval FEnv.nil expr sourceValue

theorem cpsTransform_divergence_iff (expr : FExpr) :
    FDiverges ⟨.eval expr, .nil, []⟩ ↔ CPSDiverges .nil (cpsTransform expr)

theorem cpsTransform_stuck_iff (expr : FExpr) :
    FStuck ⟨.eval expr, .nil, []⟩ ↔ CPSStuck .nil (cpsTransform expr)
```

When both sides return `cpsTransform_result_related` relates the two values by `CPSValueRel`. The source side is an abstract machine with an explicit frame stack and the target is the machine in `Machine.lean`

There is also progress and preservation for the typed source machine in `Safety.lean` and a constant folding pass on CPS terms that keeps all three outcomes (`foldAddition_correct`). `Cost.lean` counts machine transitions which is steps and not time

## Axioms

```sh
lake env lean Audit.lean
```

This goes through every declaration under `Continuance` and fails if it finds a project axiom or an unsafe definition or a theorem that depends on anything other than `propext`, `Classical.choice` and `Quot.sound`

Lean 4.24.0 and nothing outside the Lean distribution
