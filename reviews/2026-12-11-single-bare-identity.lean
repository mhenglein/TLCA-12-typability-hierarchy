import FrontierResearch.Lowering.CallCompatibleIdentity

namespace Q128IndependentReview

open FrontierResearch
open FrontierResearch.Problem5
open FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering
open FrontierResearch.Lowering.CallCompatibleIdentity
open FrontierResearch.Lowering.FiniteSharing
open FrontierResearch.Lowering.IdentityDomain
open FrontierResearch.Lowering.Rigid

/- A closed, nontrivial type used independently on both sides of an arrow.
   Here `P` is
     forall F : (* -> *). forall G : (* -> *). forall X : *. F (G X).
   Thus both the domain and result below contain two higher-kind quantifiers
   and a fresh atomic quantifier. -/
private abbrev unary : Kind := .arr .star .star
private abbrev P : Ty :=
  .all unary (.all unary (.all .star
    (.app (.var 2) (.app (.var 1) (.var 0)))))
private abbrev B : Ty := .all .star (.arr P P)

private theorem p_kind : F1.HasKind [] P .star := by
  apply F1.HasKind.all
  apply F1.HasKind.all
  apply F1.HasKind.all
  apply F1.HasKind.app
  · exact .var rfl
  · apply F1.HasKind.app
    · exact .var rfl
    · exact .var rfl

private theorem b_kind : F1.HasKind [] B .star := by
  exact .all (.arr (Shared.closed_kind p_kind) (Shared.closed_kind p_kind))

/- The raw identity is inhabited at B.  The outer universal is independent of
   the closed P on either side, so this is a direct F1 derivation. -/
private theorem identity_at_B : F1.HasType [] [] Term.identity B := by
  apply F1.HasType.gen
  apply F1.HasType.lam
  · exact Shared.closed_kind p_kind
  · exact F1.HasType.var rfl (Shared.closed_kind p_kind)

private theorem identity_at_B_omega :
    HasType [] [] Term.identity B :=
  F1.Embedding.hasType_embed identity_at_B

/- A second, genuinely different request is obtained by instantiating B's
   outer universal at P.  It is the same identity subject at the closed arrow
   P -> P, while the first request retains the outer universal. -/
private def requests : Fin 2 → Ty
  | ⟨0, _⟩ => B
  | ⟨1, _⟩ => .arr P P

private theorem request_kind (i : Fin 2) : F1.HasKind [] (requests i) .star := by
  refine Fin.cases b_kind ?_ i
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact .arr p_kind p_kind

private theorem requests_from_B (i : Fin 2) :
    HasType [] [B] (.var 0) (requests i) := by
  refine Fin.cases (.var rfl (F1.Embedding.hasKind_embed b_kind)) ?_ i
  intro j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  exact .inst (.var rfl (F1.Embedding.hasKind_embed b_kind))
    (F1.Embedding.hasKind_embed p_kind)

private theorem requests_distinct : ¬ Conv (requests 0) (requests 1) := by
  intro h
  exact NormalInversion.arrow_not_all (Problem5.Omega.Conv.sym h)

/- Q128's one_bare theorem, applied to the nontrivial bare type B, gives one
   closed F1 identity declaration p that serves B and also every actual call. -/
theorem one_nontrivial :
    ∃ p, F1.HasType [] [] Term.identity p ∧
      F1.HasType [] [p] (.var 0) B ∧ Calls p := by
  obtain ⟨p, hp, serves, calls⟩ := one_bare identity_at_B
  exact ⟨p, hp, serves, calls⟩

/- The finite theorem gives a single declaration for two different bare
   requests, B and its nontrivial P -> P instance. -/
theorem two_compatible_requests :
    ∃ p, F1.HasType [] [] Term.identity p ∧
      (∀ i, F1.HasType [] [p] (.var 0) (requests i)) ∧ Calls p := by
  obtain ⟨p, hp, family, calls⟩ := finite_bare identity_at_B_omega requests
    request_kind requests_from_B
  exact ⟨p, hp, family, calls⟩

theorem two_compatible_requests_are_distinct :
    (¬ Conv (requests 0) (requests 1)) ∧
      ∃ p, F1.HasType [] [] Term.identity p ∧
        (∀ i, F1.HasType [] [p] (.var 0) (requests i)) ∧ Calls p := by
  exact ⟨requests_distinct, two_compatible_requests⟩

/- A fresh actual argument of polymorphic type U is accepted by the same p.
   The result is checked on the application itself, not only existentially. -/
private abbrev U : Ty := Rigid.unitTy

private theorem u_kind : F1.HasKind [] U .star :=
  .all (.arr (.var rfl) (.var rfl))

theorem fresh_polymorphic_argument :
    ∃ p, F1.HasType [] [] Term.identity p ∧
      F1.HasType [] [p, U] (.var 0) p ∧
      F1.HasType [] [p, U] (.var 1) U ∧
      F1.HasType [] [p, U] (.app (.var 0) (.var 1)) U := by
  obtain ⟨p, hp, _family, calls⟩ := two_compatible_requests
  have head : F1.HasType [] [p, U] (.var 0) p := .var rfl (F1.Boundary.typing_is_proper hp)
  have arg : F1.HasType [] [p, U] (.var 1) U := .var (i := 1) (by simp) u_kind
  exact ⟨p, hp, head, arg, calls head arg⟩

/- The same check with a closed polymorphic term as the actual argument. -/
theorem fresh_closed_polymorphic_argument :
    ∃ p, F1.HasType [] [] Term.identity p ∧
      F1.HasType [] [p] (.var 0) p ∧
      F1.HasType [] [p] Term.identity U ∧
      F1.HasType [] [p] (.app (.var 0) Term.identity) U := by
  obtain ⟨p, hp, _family, calls⟩ := two_compatible_requests
  have head : F1.HasType [] [p] (.var 0) p := .var rfl (F1.Boundary.typing_is_proper hp)
  have arg : F1.HasType [] [p] Term.identity U :=
    IdentityOperator.id_first [] [p]
  exact ⟨p, hp, head, arg, calls head arg⟩

#check one_bare
#check finite_bare
#print axioms FrontierResearch.Lowering.CallCompatibleIdentity.one_bare
#print axioms FrontierResearch.Lowering.CallCompatibleIdentity.finite_bare
#print axioms one_nontrivial
#print axioms two_compatible_requests
#print axioms two_compatible_requests_are_distinct
#print axioms fresh_polymorphic_argument
#print axioms fresh_closed_polymorphic_argument

end Q128IndependentReview
