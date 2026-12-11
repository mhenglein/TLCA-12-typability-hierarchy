import FrontierResearch.Lowering.MixedSchemeTransport
import FrontierResearch.Lowering.TransportRead

/-! A check against the same source scheme and raw term as the older
counterexample. Here the choices for H I and H (λZ.X) are kept through X:=U. -/
namespace MixedObservationReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering MixedSchemeTransport

-- In de Bruijn order the body sees S, A, X.
private def body : Ty := .arr (.var 1) (.app (.var 0) (.var 2))
private abbrev u := Rigid.unitTy
private def later := body.subst (liftSub (liftSub (FiniteClients.oneSub u)))
private theorem body_kind :
    F1.HasKind [Rigid.unary,.star,.star] body .star :=
  .arr (.var rfl) (.app (.var rfl) (.var rfl))

example : Conv (.all .star (source body)) TransportBoundary.domain :=
  .all (.all (.arr .refl (ConstantQueries.backward_query (.var 0) (.var 1))))

example : Conv (source later) TransportBoundary.range :=
  .all (.arr .refl (ConstantQueries.backward_query (.var 0) u))

-- One assumption provides the original C029 lookup at either level of X.
example : HasType [] [slots later] (.var 0) TransportBoundary.range := by
  have kl : HasKind [] (slots later) .star :=
    .all (.all (.arr (.var rfl) (.app (.var rfl) (.all (.arr (.var rfl) (.var rfl))))))
  have kr : HasKind [] TransportBoundary.range .star := by
    cases LocalKinding.proper TransportBoundary.trace.typing with | arr _ h => exact h
  exact .conv (recover (b := later) (.var rfl kl))
    (.all (.arr .refl (ConstantQueries.backward_query (.var 0) u)))
    kr

-- On the earlier translation of these exact source types, *every* target term
-- fails. With the same two slots under both quantifiers, identity itself works.
example : HasType [] [] Term.identity (.arr TransportBoundary.domain TransportBoundary.range) ∧
    F1.HasType [] [] Term.identity (.arr (.all .star (slots body)) (slots later)) ∧
    (∀ m, ¬ F1.HasType [] [] m (.arr TransportBoundary.targetDomain TransportBoundary.targetRange)) := by
  have ku : F1.HasKind [] u .star := .all (.arr (.var rfl) (.var rfl))
  exact ⟨TransportBoundary.trace.typing, (pass_instance body_kind ku).2,
    TransportBoundary.no_target_arrow⟩

end MixedObservationReview

