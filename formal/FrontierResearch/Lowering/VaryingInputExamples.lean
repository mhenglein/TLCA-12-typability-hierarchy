import FrontierResearch.Lowering.VaryingInput

/-! Two real clients choose different Ω constructors of the same first-order
kind. One input has no first-order representative even up to conversion. -/
namespace FrontierResearch.Lowering.VaryingInputExamples

open Problem5 Problem5.Omega ConversionNormal QuantifiedDomain VaryingInput

private abbrev κ := Rigid.unary
private abbrev U := Rigid.unitTy
private abbrev endo (t : Ty) := Ty.arr t t
private abbrev live := Ty.abs .star (.app (.abs Rigid.high (endo (.var 1))) (.abs κ U))
private abbrev hidden := Ty.abs .star (.all Rigid.high (endo (.var 1)))
private abbrev observe := endo (.app (.var 0) U)
private abbrev tOne := Ty.arr (.all κ observe) (endo (endo U))
private abbrev tTwo := Ty.arr (.all κ U) U

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem ko : F1.HasKind [κ] observe .star :=
  let t : F1.HasKind [κ] (.app (.var 0) U) .star := .app (.var rfl) ku
  .arr t t
private theorem kOne : F1.HasKind [] tOne .star := .arr (.all ko) (.arr (.arr ku ku) (.arr ku ku))
private theorem kTwo : F1.HasKind [] tTwo .star := .arr (.all ku) ku
private theorem liveKind : HasKind [] live κ :=
  .abs (.app (.abs (.arr (.var rfl) (.var rfl))) (.abs (F1.Embedding.hasKind_embed ku)))
private theorem hiddenKind : HasKind [] hidden κ := .abs (.all (.arr (.var rfl) (.var rfl)))

private theorem hidden_not_first (h : F1.HasKind [] hidden κ) : False := by
  cases h with | abs b =>
    cases b with | all _ => exact F1.not_firstKind_order_two inferInstance

private theorem no_representative (kc : F1.HasKind [] c κ) (cv : Conv hidden c) : False := by
  have eq := LocalKinding.key_of_normal (F1.Embedding.hasKind_embed kc)
    (show BetaNormal hidden from .abs (.all (.arr .var .var))) cv.sym
  have out := (F1.conv_wellKinded (ConversionReflection.key_in_f1 kc)).2
  rw [eq] at out
  exact hidden_not_first out

private theorem reaches_one : Conv (requestType κ observe live) tOne := by
  have run : Conv (.app live U) (endo U) := .trans .beta .beta
  exact .arr .refl (.arr run run)

private theorem use_one : HasType [] [source κ] (.var 0) tOne :=
  .conv (source_instance liveKind ko) reaches_one (F1.Embedding.hasKind_embed kOne)
private theorem use_two : HasType [] [source κ] (.var 0) tTwo :=
  .conv (source_instance hiddenKind (b := U) ku) .refl (F1.Embedding.hasKind_embed kTwo)

/-- The first row observes its input at U. The second row ignores a normal
input for which no β-convertible F₁ constructor exists. -/
theorem two_source_inputs :
    live ≠ hidden ∧ (¬ F1.HasKind [] live κ) ∧
    (∀ c, F1.HasKind [] c κ → ¬ Conv hidden c) ∧
    HasType [] [] Term.identity (source κ) ∧
    HasType [] [source κ] (.var 0) tOne ∧ HasType [] [source κ] (.var 0) tTwo ∧
    ∃ p, F1.HasType [] [] Term.identity p ∧
      F1.HasType [] [p] (.var 0) tOne ∧ F1.HasType [] [p] (.var 0) tTwo := by
  refine ⟨by decide, ?_, fun c => no_representative (c := c), source_identity κ, use_one, use_two, ?_⟩
  · intro h
    cases h with | abs b => cases b with | app f _ => cases f
  · let ts (i : Fin 2) := if i = 0 then tOne else tTwo
    have kt (i : Fin 2) : F1.HasKind [] (ts i) .star := by
      dsimp [ts]; split <;> first | exact kOne | exact kTwo
    have uses (i : Fin 2) : HasType [] [source κ] (.var 0) (ts i) := by
      dsimp [ts]; split <;> first | exact use_one | exact use_two
    obtain ⟨p, h, calls⟩ := VaryingInput.all_finite ts kt uses
    exact ⟨p, h, calls 0, calls 1⟩

end FrontierResearch.Lowering.VaryingInputExamples
