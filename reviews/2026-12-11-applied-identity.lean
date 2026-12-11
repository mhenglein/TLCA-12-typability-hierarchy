import FrontierResearch.Lowering.AppliedIdentity

namespace AppliedIdentityReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega FrontierResearch.Lowering
open AppliedIdentity FixedConsumer

private abbrev A := Ty.var 0
private abbrev R := Ty.var 1
private abbrev kinds := [Kind.star,Kind.star]

-- h is bound inside the body of λx.  There are three calls and one bare x.
example : FixedOperator.occurrences 0 (localBody 3) = 4 ∧
    SaturatedCalls.Mixed.check 0 (localBody 3) = false ∧
    SingleRedex.freeWidth (.app (.lam (localBody 3)) Term.identity) = 0 := by decide

-- The result and argument are distinct rigid atoms. The fixed domain of h is asymmetric.
example (n : Nat) : F1.HasType kinds [] (.app (.lam (localBody n)) Term.identity)
    (.arr (.arr V (.arr A R)) (.arr A R)) :=
  local_at n (.var rfl) (.var rfl)

-- Direct reconstruction at an open type, using the same variable for both uses.
example : F1.HasType kinds [scheme, A, .arr V (.arr A R)]
    (.app (.app (.var 2) (.var 0)) (.app (.var 0) (.var 1))) R := by
  have id : F1.HasType kinds [] Term.identity scheme := identity_scheme
  have x : F1.HasType kinds [scheme,A,.arr V (.arr A R)] (.var 0) scheme :=
    .var rfl (F1.Boundary.typing_is_proper id)
  have kU : F1.HasKind kinds U .star := .all (.arr (.var rfl) (.var rfl))
  have h : F1.HasType kinds [scheme,A,.arr V (.arr A R)] (.var 2) (.arr V (.arr A R)) :=
    .var rfl (.arr (.arr kU (.arr kU kU)) (.arr (.var rfl) (.var rfl)))
  exact .app (.app h (asymmetric x)) (call x (.var rfl (.var rfl)))

-- The generic call works for a polymorphic argument type as well.
example : F1.HasType [] [scheme] (.app (.var 0) Term.identity) U := by
  have id : F1.HasType [] [] Term.identity scheme := identity_scheme
  exact call (.var rfl (F1.Boundary.typing_is_proper id))
    (.gen (.lam (.var rfl) (.var rfl (.var rfl))))

example : ¬ Omega.HasType [] [scheme] (.var 0) U := cannot_supply_unit

end AppliedIdentityReview
