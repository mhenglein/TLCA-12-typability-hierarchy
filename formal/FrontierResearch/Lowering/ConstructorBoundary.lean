import FrontierResearch.Lowering.ConstructorExamples
import FrontierResearch.Lowering.ConstructorInterpolation
import FrontierResearch.Lowering.ConstructorInput

/-! Separate fits for a function's input and output do not imply that its
raw application has the claimed Fω type. -/
namespace FrontierResearch.Lowering.ConstructorBoundary

open Problem5 Problem5.Omega ConstructorExamples

/-- The independent input and result each admit a closed first-order
constructor. The function, operand and proposed result have closed inhabitants.
The combined type forces one constructor, and the original application cannot
have it, even in Fω. -/
theorem two_fits_do_not_compose :
    (∃ g, F1.HasKind [] g Rigid.unary ∧ Conv (.app g U) U ∧ Conv (.app g V) V) ∧
    (∃ g, F1.HasKind [] g Rigid.unary ∧ Conv (.app g W) U) ∧
    F1.HasType [] [] (.lam Term.identity) opType ∧
    F1.HasType [] [] (.lam Term.identity) (.arr U V) ∧
    F1.HasType [] [] Term.identity (.arr U U) ∧
    ¬ HasType [] [] (F1.Q010.numeral 1) (.arr opType (.arr (.arr U V) (.arr U U))) := by
  have ku := ConstructorInterpolation.U_first_kind
  refine ⟨⟨.abs .star (.var 0), .abs (.var rfl), .beta, .beta⟩,
    ⟨.abs .star U, .abs (Shared.closed_kind ku), .beta⟩, inhabited_and_incomparable.1,
    .lam ku (.lam ku (.var rfl ku)), .lam ku (.var rfl ku), ?_⟩
  intro source
  obtain ⟨vs,args,u,v,w,_⟩ := ConstructorSource.recover
    (ks := [Rigid.unary]) (l := .app (.var 0) U) (r := .app (.var 0) V)
    (s := .app (.var 0) W) (t := .app (.var 0) W) source
  cases args with
  | cons kg tail =>
    cases tail
    have same := ConstructorInterpolation.mixed_heads_identity kg u v
    exact NormalInversion.arrow_not_all ((ConstructorInterpolation.identity_at (T := W) same).sym.trans w)


/-- The proposed opposite-order pair cannot be the declared operand of this
operator in a typing of E. Both the operator and that operand have closed
first-order inhabitants. -/
theorem swapped_call_impossible :
    F1.HasType [] [] (.lam Term.identity) (UnaryInterface.operator U V U) ∧
      F1.HasType [] [] (.lam Term.identity) (.arr V U) ∧
      ¬ HasType [] [] (F1.Q010.numeral 1) (UnaryInterface.requested U V U V U) := by
  have kg : F1.HasKind [Rigid.unary] (.var 0) Rigid.unary := .var rfl
  have ku := ConstructorInterpolation.U_first_kind
  have kv := ConstructorInterpolation.V_first_kind
  have arg := F1.HasKind.arr (.app kg (Shared.closed_kind ku)) (.app kg (Shared.closed_kind kv))
  have fn : F1.HasType [] [] (.lam Term.identity) (UnaryInterface.operator U V U) :=
    .gen (.lam arg (.gen (.lam (.var rfl) (.var rfl (.var rfl)))))
  refine ⟨fn,ConstructorInterpolation.inhabited_controls.2,fun h => ?_⟩
  exact ConstructorInterpolation.no_closed_swap ((ConstructorInput.unary_iff
    ConstructorInterpolation.U_kind ConstructorInterpolation.V_kind ConstructorInterpolation.U_kind
    ConstructorInterpolation.V_kind ConstructorInterpolation.U_kind).mp h)

end FrontierResearch.Lowering.ConstructorBoundary
