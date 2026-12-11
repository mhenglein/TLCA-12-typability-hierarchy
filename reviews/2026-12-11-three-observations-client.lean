import FrontierResearch.Lowering.RepeatedPackedObservation

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega FrontierResearch.Lowering
open PackedObservationFamily UnaryProbe GenericInterfaceSelectors

namespace MixedWidthCheck

private abbrev a := Rigid.unitTy
private abbrev b := Ty.all .star a
private abbrev mixed := Targets.cons .star (.arr (.var 0) (.var 0))
  (.cons .star (.arr (.var 0) (.var 0)) (.last .star a))

private theorem different : ¬ Conv a b := by
  intro eq
  exact (by decide : a ≠ b) (ObserverPairs.same_normal (.all (.arr .var .var))
    (.all (.all (.arr .var .var))) eq)

example (ps : Fin 1 → Ty) : ¬ ∃ d, HasKind [] d (arrows 1 .star) ∧
    Reads d ps mixed idInput ∧ Reads d ps mixed arrowInput ∧ Reads d ps mixed rightBranchInput := by
  intro rows
  have cover := (three_rows_iff ps mixed).mp rows
  obtain ⟨i,aa⟩ := cover a (.head _)
  obtain ⟨j,bb⟩ := cover b (.tail _ (.tail _ (.head _)))
  have ij : i = j := Subsingleton.elim _ _
  exact different (aa.sym.trans (ij ▸ bb))

example : ∃ d, F1.HasKind [] d (arrows 2 .star) ∧
    ∀ f, Reads d (fun i : Fin 2 => if i.val = 0 then a else b) mixed f := by
  apply all_of_cover
  intro t mem
  change t ∈ [a,a,b] at mem
  simp at mem
  rcases mem with ht | ht
  · exact ⟨0,ht ▸ .refl⟩
  · exact ⟨1,ht ▸ .refl⟩

end MixedWidthCheck
