import FrontierResearch.Lowering.HeadResultPath

/-! One unrestricted ordinary β-step to a free head suffices for a bottom
typing. At the contracted binder the new head comes from the body itself
or from the operand substituted at that binder. -/
namespace FrontierResearch.Lowering.FreeHeadStep
open Problem5 Problem5.Omega Subject FreeHeadLowering FreeOperand CriticalDemands

private theorem head_origin (b u : Term) (free : freeHead 0 (inst b u) = true) :
    freeHead 1 b = true ∨ freeHead 0 u = true := by
  induction b with
  | var i => cases i with
    | zero => exact .inr free
    | succ i => exact .inl (by simp [freeHead])
  | lam => cases free
  | app f _ ih _ => exact ih free

/-- Use an operand's own F₁ judgment. A bottom-typed function may specialize
to that domain and still return bottom. Free names may be shared. -/
theorem apply (head : AtBottom f) (operand : F1.Typable u) : AtBottom (.app f u) := by
  obtain ⟨n,hf⟩ := head
  let N := max n (SingleRedex.freeWidth u)
  obtain ⟨a,hu⟩ := CriticalHead.common_context (n := N) operand (Nat.le_max_right ..)
  have kb : F1.HasKind [] bottom .star := .all (.var rfl)
  exact ⟨N, .app (.inst (grow hf (Nat.le_max_left ..)) (.arr (F1.Boundary.typing_is_proper hu) kb)) hu⟩

/-- Reuse the given source typing, irrespective of the number of marked
occurrences or the position contracted. The conclusion types the original subject. -/
theorem one_step (st : Step m w) (typed : F1.Typable m) (free : freeHead 0 w = true) : AtBottom m := by
  induction st with
  | beta b u =>
    rcases head_origin b u free with body | arg
    · exact HeadResultPath.root_free_body body typed
    · have hu := free_at_bottom arg (FixedResultReduction.argument_typable typed)
      obtain ⟨d,g,t,first,wf,src⟩ := typed
      have dest : F1.Typable (inst b u) :=
        ⟨d,g,t,first,wf,SubjectPreservation.typing_step src wf (.beta b u)⟩
      exact expand_bottom (vs := []) (b := b) hu (free_at_bottom free dest)
  | lam => cases free
  | left _ ih =>
    exact apply (ih (FixedResultReduction.function_typable typed) free)
      (FixedResultReduction.argument_typable typed)
  | right => exact free_at_bottom free typed

end FrontierResearch.Lowering.FreeHeadStep
