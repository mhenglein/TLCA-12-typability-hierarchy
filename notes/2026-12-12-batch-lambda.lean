import FrontierResearch.Lowering.RoundPair

/-! Issue 188. Run from formal with lake env lean -t 0 ../notes/2026-12-12-batch-lambda.lean -/
namespace BatchLambdaReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega FrontierResearch.Lowering
open Subject SingleRedex FixedOperator NormalHead
open UniformArrowOperand (calls)
open CriticalDemands (context)

private abbrev x := Term.var 0
private abbrev y := Term.var 1
private abbrev I := Term.identity
private abbrev B := Term.app y x
private abbrev idTy := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev input := Term.app I (.lam (.app I B))

-- (λs.s) (λy.I (z y)) ⇒ λy.I (z y) ⇒ λy.z y.
-- The first development deliberately leaves a call below the lambda.
theorem unfinished : Develop input (.lam (.app I B)) ∧
    Develop (.app I B) B ∧ 0 < redexes (.lam (.app I B)) :=
  ⟨.beta (.refl x) (.refl _) (by decide),.beta (.refl x) (.refl B) (by decide),by decide⟩

theorem identity : F1.HasType [] (context 1) input idTy :=
  RoundPair.identity_input (k := 1) unfinished.1 unfinished.2.1 rfl (by decide)
    (by intro a h; cases h) (by decide)

-- (λs.λy.s y) z projects no operand at the root. It enters
-- the body with the type of the substituted variable in its environment.
theorem body : F1.HasType [] (context 1) (.app (.lam (.lam B)) x) idTy := by
  have h : Develop (.app (.lam (.lam B)) x) (.lam B) :=
    .beta (.refl (.lam B)) (.refl x) (by decide)
  exact RoundPair.identity_input (k := 1) h (.refl B) rfl (by decide)
    (by intro a eq; cases eq) (by decide)

-- An open projection under an arbitrary, possibly polymorphic type.
example (h : F1.HasType d g x p) : F1.HasType d g (.app I (.app I x)) p :=
  RoundPair.projection (.beta (.refl x) (.beta (.refl x) (.refl x) (by decide)) (by decide)) rfl h

-- The sufficient conditions exclude self-application, a returned
-- lambda and an unreduced body for three different reasons.
example : calls 0 (.app x x) = true := by decide
example : ¬ (∀ a, Term.lam B ≠ .lam a) := fun h => h B rfl
example : redexes (.app I B) ≠ 0 := by decide

#print axioms RoundPair.projection
#print axioms RoundPair.identity_input
#print axioms identity
#print axioms body
end BatchLambdaReview
