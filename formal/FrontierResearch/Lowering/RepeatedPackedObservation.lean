import FrontierResearch.Lowering.PackedObservationFamily

/-! At a repeated universal leaf, two monomorphic rows can succeed at the
wrong stored point. The third asymmetric row detects the missing leaf. -/
namespace FrontierResearch.Lowering.RepeatedPackedObservation

open Problem5 Problem5.Omega
open GenericInterfaceSelectors PackedObservationFamily
open UnaryProbe (idInput arrowInput)

private abbrev U : Ty := Rigid.unitTy
private abbrev S : Ty := Ty.arr U U
private abbrev T : Ty := rightBranchInput
private abbrev targets : Targets :=
  .cons .star (.arr (.var 0) (.var 0)) (.last .star (.arr (.var 0) (.var 0)))
private abbrev H : Ty := observer targets
private abbrev atS : Fin 1 → Ty := fun _ => S
private abbrev atU : Fin 1 → Ty := fun _ => U

/-- All three tests are unary first-order constructors. Both the target
leaf and the competing storage point have a closed identity inhabitant. -/
theorem typed_inputs :
    F1.HasKind [] idInput Rigid.unary ∧ F1.HasKind [] arrowInput Rigid.unary ∧
    F1.HasKind [] T Rigid.unary ∧ F1.HasType [] [] Term.identity U ∧ F1.HasType [] [] Term.identity S := by
  have ku := F1.Boundary.typing_is_proper F1.polymorphicIdentity
  exact ⟨.abs (.var rfl),.abs (.arr (.var rfl) (.var rfl)),.abs (.arr (.var rfl) (.arr (.var rfl) (.var rfl))),
    F1.polymorphicIdentity,.lam ku (.var rfl ku)⟩

private theorem observer_equation (f : Ty) :
    Conv (.app H f) (.arr (.app f U) (.app f U)) := by
  simpa [H, targets, U, Rigid.unitTy, Targets.pack] using (observer_at targets f)

/-- The fixed storage point is not the universal point inspected by `H`. -/
theorem storage_point_not_U : ¬ Conv S U := UnaryProbe.arrow_ne_all

/-- The identity decoder works at the fixed point for both `I` and `Δ`. -/
theorem identity_decoder_two_rows :
    F1.HasKind [] idInput (arrows 1 .star) ∧
      Reads idInput atS targets idInput ∧
      Reads idInput atS targets arrowInput := by
  refine ⟨typed_inputs.1, ?_, ?_⟩
  · change Conv (.app idInput (.app idInput S)) (.app H idInput)
    have left₁ : Conv (.app idInput (.app idInput S)) (.app idInput S) := .beta
    have left₂ : Conv (.app idInput S) S := .beta
    exact (left₁.trans left₂).trans
      ((observer_equation idInput).trans (.arr .beta .beta)).sym
  · change Conv (.app idInput (.app arrowInput S)) (.app H arrowInput)
    have left₁ : Conv (.app idInput (.app arrowInput S)) (.app arrowInput S) := .beta
    have left₂ : Conv (.app arrowInput S) (.arr S S) := .beta
    exact (left₁.trans left₂).trans
      ((observer_equation arrowInput).trans (.arr .beta .beta)).sym

/-- Three monomorphic rows cannot share one closed unary decoder at `S`. -/
theorem no_three_row_decoder :
    ¬ ∃ d, HasKind [] d (arrows 1 .star) ∧
      Reads d atS targets idInput ∧
      Reads d atS targets arrowInput ∧
      Reads d atS targets T := by
  intro rows
  obtain ⟨_,eq⟩ := (three_rows_iff atS targets).mp rows U (.head _)
  exact storage_point_not_U eq

/-- If the storage point itself is `U`, the packed decoder exists for every
constructor.  This is the positive control supplied by `all_of_cover`. -/
theorem universal_storage_control :
    ∃ d, F1.HasKind [] d (arrows 1 .star) ∧
      ∀ f, Reads d atU targets f := by
  apply all_of_cover
  intro t ht
  simp [Targets.types] at ht
  subst t
  exact ⟨0, Conv.refl⟩

end FrontierResearch.Lowering.RepeatedPackedObservation
