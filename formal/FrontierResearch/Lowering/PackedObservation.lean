import FrontierResearch.Lowering.PackedObservationFamily

/-! Two inhabited, inequivalent universal tests give one explicit packed
output whose exact observation width is two. -/
namespace FrontierResearch.Lowering.PackedObservation
open Problem5 Problem5.Omega PackedObservationFamily GenericInterfaceSelectors
open UnaryProbe (idInput arrowInput)

private abbrev A := Rigid.unitTy
private abbrev B := Ty.all .star A
private abbrev targets := Targets.cons .star (.arr (.var 0) (.var 0)) (.last .star A)
private abbrev packed := observer targets

theorem inhabited_tests : F1.HasType [] [] Term.identity A ∧ F1.HasType [] [] Term.identity B :=
  ⟨F1.polymorphicIdentity, .gen (.gen (.lam (.var rfl) (.var rfl (.var rfl))))⟩

private theorem distinctAB : ¬ Conv A B := by
  intro eq
  exact (by decide : A ≠ B) (ObserverPairs.same_normal
    (.all (.arr .var .var)) (.all (.all (.arr .var .var))) eq)

private theorem separate : targets.types.Pairwise (fun a b => ¬ Conv a b) := by
  change List.Pairwise _ [A,B]
  simpa using distinctAB

theorem packed_kind : HasKind [] packed Finite.highKind := by
  apply observer_kind
  intro t mem
  change t ∈ [A,B] at mem
  simp at mem
  rcases mem with rfl | rfl
  · exact F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper inhabited_tests.1)
  · exact F1.Embedding.hasKind_embed (F1.Boundary.typing_is_proper inhabited_tests.2)

theorem packed_observations :
    Conv (.app packed idInput) (.arr A B) ∧
      Conv (.app packed arrowInput) (.arr (.arr A A) (.arr B B)) :=
  ⟨(observer_at targets idInput).trans (.arr .beta .beta),
    (observer_at targets arrowInput).trans (.arr .beta .beta)⟩

theorem no_single_packed_decoder :
    ¬ ∃ D S, HasKind [] D Finite.unaryKind ∧ HasKind [] S .star ∧
      Conv (.app D (.app idInput S)) (.arr A B) ∧
      Conv (.app D (.app arrowInput S)) (.arr (.arr A A) (.arr B B)) := by
  rintro ⟨d,s,kd,_,first,second⟩
  let points (_ : Fin 1) := s
  have l : Reads d points targets idInput := first.trans packed_observations.1.sym
  have r : Reads d points targets arrowInput := second.trans packed_observations.2.sym
  have bad : 2 ≤ 1 := (minimum_points targets separate).1 points kd l r
  omega

theorem two_points_suffice :
    ∃ d, F1.HasKind [] d (arrows 2 .star) ∧ ∀ f, Reads d targets.types.get targets f :=
  (minimum_points targets separate).2

end FrontierResearch.Lowering.PackedObservation
