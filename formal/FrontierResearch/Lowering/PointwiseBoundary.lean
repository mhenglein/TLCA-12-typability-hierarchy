import FrontierResearch.Lowering.SingleObservation
import FrontierResearch.Lowering.PointwiseSelfApplication
import FrontierResearch.Lowering.HeadNormalization

/-! A uniform selector declaration fails on a term that uses the same
single observation on both sides. A proper quantifier recovers this case. -/
namespace FrontierResearch.Lowering.PointwiseBoundary

open Problem5 Problem5.Omega
open PointwiseSelfApplication

/-- At every term and in every source context, the two declarations of the
self-application example can be interchanged at the result. -/
theorem single_result (m : Term) :
    HasType d ctx m S ↔ HasType d ctx m U :=
  SingleObservation.typing_iff
    (g := G) (HasKind.abs (HasKind.var (i := 0) (d := .star :: d) rfl))
    (e := .arr (.var 0) (.var 0)) (.arr (.var rfl) (.var rfl))

theorem single_assumption (m : Term) :
    HasType d (S :: ctx) m b ↔ HasType d (U :: ctx) m b :=
  SingleObservation.assumption_iff
    (g := G) (HasKind.abs (HasKind.var (i := 0) (d := .star :: d) rfl))
    (e := .arr (.var 0) (.var 0)) (.arr (.var rfl) (.var rfl))

/-- Giving δ this declaration would make the nonterminating Ω typable. -/
theorem no_shared : ¬ F1.HasType [] [] delta carrier :=
  fun h => HeadNormalization.loop_not_typable (shared_declaration_implies_omega_typable h)

/-- Increasing selector arity, including choosing zero, cannot type the
self-application function at this declaration. The identity inhabits each width. -/
theorem all_widths (n : Nat) :
    F1.HasType [] [] Term.identity (GenericInterfaceSelectors.carrierScheme n pattern pattern) ∧
    ¬ F1.HasType [] [] delta (GenericInterfaceSelectors.carrierScheme n pattern pattern) :=
  ⟨GenericInterfaceSelectors.carrier_identity n pattern,
    fun h => HeadNormalization.loop_not_typable (shared_declaration_implies_omega_any_width n h)⟩

/-- The identical δ has a different F₁ typing. The rejected declaration is
itself inhabited, so the obstruction depends on the function body. -/
theorem comparison :
    HasType [] [] delta (.arr S S) ∧ F1.HasType [] [] delta (.arr U U) ∧
      F1.HasType [] [] Term.identity carrier ∧ ¬ F1.HasType [] [] delta carrier :=
  ⟨delta_source, delta_f1, GenericInterfaceSelectors.carrier_identity 1 pattern, no_shared⟩

end FrontierResearch.Lowering.PointwiseBoundary
