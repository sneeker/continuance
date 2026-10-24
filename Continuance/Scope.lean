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

def CPSContinuationScoped (ambient : List Nat) (continuation : CPSAtom → Nat → CPSExpr) : Prop :=
  ∀ more, (∀ name ∈ ambient, name ∈ more) → ∀ atom supply,
    atom.scoped more = true → (continuation atom supply).scoped more = true

theorem cpsCompile_scoped (expr : FExpr)
    (valid : expr.scoped vars.length = true)
    (included : ∀ name ∈ vars, name ∈ ambient)
    (next : CPSContinuationScoped ambient continuation) :
    (cpsCompile expr vars supply continuation).scoped ambient = true := by
  induction expr generalizing vars ambient supply continuation with
  | int value => exact next ambient (fun _ h => h) (.int value) supply rfl
  | var index =>
      have bound : index < vars.length := by simpa [FExpr.scoped] using valid
      have indexed := List.getElem?_eq_getElem bound
      simp only [cpsCompile, indexed]
      apply next ambient (fun _ h => h)
      simp [CPSAtom.scoped, included _ (List.getElem_mem bound)]
  | add left right ihLeft ihRight =>
      obtain ⟨leftValid, rightValid⟩ := Bool.and_eq_true_iff.mp valid
      apply ihLeft leftValid included
      intro more extension leftAtom leftSupply leftScoped
      have variables : ∀ name ∈ vars, name ∈ more := fun name member => extension name (included name member)
      have rightScoped : (cpsCompile right vars leftSupply (fun rightAtom finalSupply =>
          .letAdd finalSupply leftAtom rightAtom
            (continuation (.var finalSupply) (finalSupply + 1)))).scoped more = true := by
        apply ihRight rightValid variables
        intro final finalExtension rightAtom finalSupply rightAtomScoped
        have leftAtomScoped := cpsAtom_scoped_mono finalExtension leftScoped
        have finalNext := next (finalSupply :: final)
          (fun name member => List.mem_cons_of_mem _ (finalExtension name (extension name member)))
          (.var finalSupply) (finalSupply + 1) (by simp [CPSAtom.scoped])
        simp [CPSExpr.scoped, leftAtomScoped, rightAtomScoped, finalNext]
      simp [cpsGuard, CPSExpr.scoped, leftScoped, rightScoped]
  | letE bound body ihBound ihBody =>
      obtain ⟨boundValid, bodyValid⟩ := Bool.and_eq_true_iff.mp valid
      apply ihBound boundValid included
      intro more extension atom nextSupply atomScoped
      have bodyScoped : (cpsCompile body (nextSupply :: vars) (nextSupply + 1) continuation).scoped
          (nextSupply :: more) = true := by
        apply ihBody (by simpa using bodyValid)
          (by intro name member; rcases List.mem_cons.mp member with rfl | member
              · simp
              · exact List.mem_cons_of_mem _ (extension name (included name member)))
        intro final finalExtension a s aScoped
        exact next final (fun name member => finalExtension name
          (List.mem_cons_of_mem _ (extension name member))) a s aScoped
      simp [CPSExpr.scoped, atomScoped, bodyScoped]
  | ifZero test yes no ihTest ihYes ihNo =>
      obtain ⟨⟨testValid, yesValid⟩, noValid⟩ := Bool.and_eq_true_iff.mp valid |>.imp_left Bool.and_eq_true_iff.mp
      apply ihTest testValid included
      intro more extension atom nextSupply atomScoped
      have variables : ∀ name ∈ vars, name ∈ more := fun name member => extension name (included name member)
      have continuationScoped : CPSContinuationScoped more continuation := by
        intro final finalExtension a s aScoped
        exact next final (fun name member => finalExtension name (extension name member)) a s aScoped
      have yesScoped := ihYes (supply := nextSupply) yesValid variables continuationScoped
      have noScoped := ihNo (supply := nextSupply) noValid variables continuationScoped
      simp [CPSExpr.scoped, atomScoped, yesScoped, noScoped]
  | lam body ih =>
      have bodyScoped : (cpsCompile body ((supply + 1) :: vars) (supply + 3)
          (fun atom _ => .jump (.var (supply + 2)) atom)).scoped
          ((supply + 1) :: (supply + 2) :: ambient) = true := by
        apply ih (by simpa [FExpr.scoped] using valid)
          (by intro name member; rcases List.mem_cons.mp member with rfl | member
              · simp
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (included name member)))
        intro more extension atom nextSupply atomScoped
        apply Bool.and_eq_true_iff.mpr
        exact ⟨by simp [CPSAtom.scoped, extension (supply + 2) (by simp)], atomScoped⟩
      have nextScoped := next (supply :: ambient) (fun _ h => List.mem_cons_of_mem _ h)
        (.var supply) (supply + 3) (by simp [CPSAtom.scoped])
      simpa [cpsCompile, CPSExpr.scoped] using Bool.and_eq_true_iff.mpr ⟨bodyScoped, nextScoped⟩
  | app fn arg ihFn ihArg =>
      obtain ⟨fnValid, argValid⟩ := Bool.and_eq_true_iff.mp valid
      apply ihFn fnValid included
      intro more extension fnAtom fnSupply fnScoped
      apply ihArg argValid (fun name member => extension name (included name member))
      intro final finalExtension argAtom argSupply argScoped
      have fnScoped := cpsAtom_scoped_mono finalExtension fnScoped
      have nextScoped := next ((argSupply + 1) :: final)
        (fun name member => List.mem_cons_of_mem _ (finalExtension name (extension name member)))
        (.var (argSupply + 1)) (argSupply + 2) (by simp [CPSAtom.scoped])
      have fnNext := cpsAtom_scoped_mono (fun name member => List.mem_cons_of_mem argSupply member) fnScoped
      have argNext := cpsAtom_scoped_mono (fun name member => List.mem_cons_of_mem argSupply member) argScoped
      apply Bool.and_eq_true_iff.mpr
      refine ⟨nextScoped, ?_⟩
      apply Bool.and_eq_true_iff.mpr
      exact ⟨Bool.and_eq_true_iff.mpr ⟨fnNext, argNext⟩, by simp [CPSAtom.scoped]⟩
  | letRec fn body ihFn ihBody =>
      obtain ⟨fnValid, bodyValid⟩ := Bool.and_eq_true_iff.mp valid
      have fnScoped : (cpsCompile fn ((supply + 1) :: supply :: vars) (supply + 3)
          (fun atom _ => .jump (.var (supply + 2)) atom)).scoped
          ((supply + 1) :: supply :: (supply + 2) :: ambient) = true := by
        apply ihFn (by simpa using fnValid)
          (by intro name member; simp only [List.mem_cons] at member ⊢
              rcases member with rfl | rfl | member
              · simp
              · simp
              · exact Or.inr (Or.inr (Or.inr (included name member))))
        intro more extension atom nextSupply atomScoped
        apply Bool.and_eq_true_iff.mpr
        exact ⟨by simp [CPSAtom.scoped, extension (supply + 2) (by simp)], atomScoped⟩
      have bodyScoped : (cpsCompile body (supply :: vars) (supply + 3) continuation).scoped
          (supply :: ambient) = true := by
        apply ihBody (by simpa using bodyValid)
          (by intro name member; rcases List.mem_cons.mp member with rfl | member
              · simp
              · exact List.mem_cons_of_mem _ (included name member))
        intro more extension atom nextSupply atomScoped
        exact next more (fun name member => extension name (List.mem_cons_of_mem _ member))
          atom nextSupply atomScoped
      simpa [cpsCompile, CPSExpr.scoped] using Bool.and_eq_true_iff.mpr ⟨fnScoped, bodyScoped⟩

theorem cpsTransform_scoped (valid : expr.scoped 0 = true) :
    (cpsTransform expr).scoped [] = true := by
  apply cpsCompile_scoped (vars := []) (ambient := []) expr valid (by simp)
  intro more extension atom supply atomScoped
  simpa [CPSExpr.scoped, CPSAtom.scoped] using atomScoped

end Continuance
