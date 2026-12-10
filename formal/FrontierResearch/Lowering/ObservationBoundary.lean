import FrontierResearch.Lowering.ObservationBody
import FrontierResearch.Lowering.FixedResultReduction

/-! Dropping supplier normality in the source classifier reaches TLCA #12
even if the target need supply only some typing of the subject. -/
namespace FrontierResearch.Lowering.ObservationBoundary

open Problem5 Problem5.Omega ConversionNormal ObservationBody ObserverVariable

/-- The higher-order two-observation type used by the erasing wrapper is accepted. -/
theorem accepts_projection : ∃ p, candidate S_kind = some p := by
  have normal : BetaNormal S := .all (.arr (.app .var (.abs .var) (by intros _ _ bad; cases bad))
    (.arr (.app .var (.abs (.arr .var .var)) (by intros _ _ bad; cases bad))
      (.app .var (.abs .var) (by intros _ _ bad; cases bad))))
  unfold candidate
  rw [LocalKinding.key_of_normal S_kind normal .refl]
  exact ⟨_, rfl⟩

/-- Even one root step to K can carry an arbitrary Fω program in its
discarded operand. Giving all such accepted subjects *some* F₁ typing is
equivalent to the original collapse conjecture. -/
theorem one_step_iff_collapse :
    (∀ (a : Ty) (ka : HasKind [] a .star) (p : Ty), candidate ka = some p →
      ∀ m, HasType [] [] m a → Subject.rootBeta m = some K → F1.Typable m) ↔
    ∀ m, Omega.Typable m → F1.Typable m := by
  constructor
  · intro accepted
    obtain ⟨p, hit⟩ := accepts_projection
    exact FixedResultReduction.collapse_iff_S.mpr (accepted _ S_kind p hit)
  · intro collapse a _ _ _ m h _
    exact collapse m ⟨[], [], a, by simp, h⟩

end FrontierResearch.Lowering.ObservationBoundary
