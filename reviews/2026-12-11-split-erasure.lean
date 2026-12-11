import FrontierResearch.Lowering.SplitErasure
import FrontierResearch.Lowering.JointReturned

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


/-- The discarded identity is used at a type genuinely depending on H. Its
source trace instantiates H at order two; the raw split can ignore that choice. -/
private def highDiscard : OmegaTrace.Trace [] [] (discard I) U := by
  have kx : HasKind [.star] (.var 0) .star := .var rfl
  have ki : HasKind [Rigid.high,.star] ReturnedFunction.hI .star := .app (.var rfl) (.abs (.var rfl))
  have param : OmegaTrace.Trace [Rigid.high,.star] [Ty.var 1] I
      (.arr ReturnedFunction.hI ReturnedFunction.hI) := .lam ki (.var rfl ki)
  have generalized : OmegaTrace.Trace [.star] [Ty.var 0] I
      (.all Rigid.high (.arr ReturnedFunction.hI ReturnedFunction.hI)) := .gen param
  let payload := OmegaTrace.Trace.inst generalized (ReturnedFunction.high_kind (d := [.star]) false)
  exact .gen (.lam kx (.app (.lam (LocalKinding.proper payload.typing) (.var (i := 1) rfl kx)) payload))

theorem high_source_operand :
    LocalReduction.firstOnly highDiscard = false ∧
      ComputedInstanceControls.highArguments highDiscard = [ReturnedFunction.high false] ∧
      F1.HasType [] [] (discard I) U := by
  refine ⟨rfl, rfl, SplitErasure.identity highDiscard.typing ?_ ?_⟩
  · rw [one]; rfl
  · unfold normalDiscarded; rw [one]; rfl

/-- A supplier-body certificate is enough for both client uses even when the
given operand trace fails the ordinary-instantiation check. -/
theorem joint_with_high_operand
    (proof : OmegaTrace.Trace [Rigid.high] [U] b (ReturnedFunction.endo ReturnedFunction.hI ReturnedFunction.hD))
    (ok : JointReturned.bodyOK proof = true) :
    F1.HasType [] [] (ReturnedFunction.programAt b (discard I)) ReturnedFunction.result := by
  apply JointReturned.lower_split_program proof ok highDiscard.typing
  · rw [one]; rfl
  · unfold normalDiscarded; rw [one]; rfl

end FrontierResearch.Lowering.ReviewSplitErasure
