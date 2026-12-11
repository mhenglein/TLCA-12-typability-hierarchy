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

-- Both the declaration and the result U are closed. Ambient kinds cannot rescue this lookup.
example (d : List Kind) : ¬ Omega.HasType d [scheme] (.var 0) U := by
  intro typed
  have ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
  have ks := F1.Boundary.typing_is_proper (identity_scheme (d := []) (g := []))
  let sub := fun i : Nat => LookupHeads.constantAt (d[i]?.getD .star) U
  have valid : LocalSubstitution.Valid d [] sub := by
    intro i k look
    simpa [sub,look] using LookupHeads.constantAt_kind (d := []) k ku
  apply cannot_supply_unit
  simpa only [List.map_cons,List.map_nil,Shared.closed_sub ku,Shared.closed_sub ks] using
    PointwiseSource.substitute_types typed valid

example : F1.HasType [] [] (.app Term.identity Term.identity) V :=
  call identity_scheme (asymmetric identity_scheme)

end AppliedIdentityReview
