import FrontierResearch.Lowering.SplitErasure
import FrontierResearch.Lowering.ForwardingBoundary

/-! Kernel checks of exact residuals, including a discarded divergent term
and an erased operand which refers to its surrounding lambda. -/
namespace FrontierResearch.Lowering.ReviewSplitErasure
open Problem5 Problem5.Omega Subject SingleRedex SplitErasure ForwardingBoundary

private abbrev I := Term.identity
private abbrev loop := Term.app Term.selfApp Term.selfApp
private abbrev U := Rigid.unitTy

private theorem id_split : split I = ⟨I, []⟩ := by rw [split_step]; rfl

private theorem one : split (discard I) = ⟨I, [I]⟩ := by
  rw [split_step]
  change (⟨(split I).subject, (split I).discarded ++ (split I).subject :: (split I).discarded⟩ : Parts) = _
  rw [id_split]
  rfl

theorem nested : split (discard (discard I)) = ⟨I, [I,I]⟩ := by
  rw [split_step]
  change (⟨(split I).subject, (split I).discarded ++ (split (discard I)).subject :: (split (discard I)).discarded⟩ : Parts) = _
  rw [id_split,one]
  rfl

theorem nested_lowers : F1.HasType [] [] (discard (discard I)) U := by
  apply SplitErasure.identity (discard_source (discard_source Omega.polymorphicIdentity))
  · rw [nested]; rfl
  · unfold normalDiscarded
    rw [nested]; rfl

private theorem loop_split : split loop = ⟨loop, []⟩ := by rw [split_step]; rfl

theorem discarded_loop : split (discard loop) = ⟨I, [loop]⟩ := by
  rw [split_step]
  change (⟨(split I).subject, (split I).discarded ++ (split loop).subject :: (split loop).discarded⟩ : Parts) = _
  rw [id_split,loop_split]
  rfl

theorem loop_is_an_obligation : normalDiscarded (discard loop) = false ∧ ¬ F1.Typable (discard loop) := by
  constructor
  · unfold normalDiscarded; rw [discarded_loop]; rfl
  · intro h
    have allDead := ((correct _).typable.mp h).2
    rw [discarded_loop] at allDead
    exact HeadNormalization.loop_not_typable (allDead loop (by simp))

theorem open_erasure : split (discard (.var 0)) = ⟨discard (.var 0), []⟩ ∧
    redexes (discard (.var 0)) = 1 ∧ F1.HasType [] [] (discard (.var 0)) U := by
  refine ⟨by rw [split_step]; rfl, rfl, ?_⟩
  have k : F1.HasKind [.star] (.var 0) .star := .var rfl
  exact .gen (.lam k (.app (.lam k (.var (i := 1) rfl k)) (.var (i := 0) rfl k)))

end FrontierResearch.Lowering.ReviewSplitErasure
