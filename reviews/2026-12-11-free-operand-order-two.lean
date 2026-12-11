import FrontierResearch.Lowering.FreeOperand

namespace FreeOperandOrderTwoReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering

-- H is the sole higher-order variable. It receives the closed unary
-- constructors I = λZ.Z and D = λZ.Z→Z.
private abbrev I := Ty.abs .star (.var 0)
private abbrev D := Ty.abs .star (.arr (.var 0) (.var 0))
private abbrev L := Ty.app (.var 0) I
private abbrev R := Ty.app (.var 0) D
private abbrev G := Ty.arr L R
private abbrev F := Ty.arr R (.arr R (.arr L L))

-- λf.λg.λw.(λa.f a a w) (g w). The same w occurs in both children.
private def consumer : Term := .lam (.app (.app (.app (.var 3) (.var 0)) (.var 0)) (.var 1))
private def operand : Term := .app (.var 1) (.var 0)
private def program : Term := .lam (.lam (.lam (.app consumer operand)))

theorem source : HasType [] [] program (.all Rigid.high (.arr F (.arr G (.arr L L)))) := by
  have kl : HasKind [Rigid.high] L .star := .app (.var rfl) (.abs (.var rfl))
  have kr : HasKind [Rigid.high] R .star := .app (.var rfl) (.abs (.arr (.var rfl) (.var rfl)))
  have kg : HasKind [Rigid.high] G .star := .arr kl kr
  have kf : HasKind [Rigid.high] F .star := .arr kr (.arr kr (.arr kl kl))
  have body : HasType [Rigid.high] [R,L,G,F]
      (.app (.app (.app (.var 3) (.var 0)) (.var 0)) (.var 1)) L :=
    .app (.app (.app (.var rfl kf) (.var rfl kr)) (.var rfl kr)) (.var rfl kl)
  have arg : HasType [Rigid.high] [L,G,F] operand R := .app (.var rfl kg) (.var rfl kl)
  exact .gen (.lam kf (.lam kg (.lam kl (.app (.lam kr body) arg))))

/-- Use the global application rule at the actual nonnormal subterm,
then return a closed F₁ typing of precisely the original subject. -/
theorem lowered : ∃ t, F1.HasType [] [] program t := by
  have two := (FreeOperand.app_iff (f := consumer) (v := operand) rfl).mpr
    ⟨SingleRedex.normal_typable rfl, SingleRedex.normal_typable rfl⟩
  have closed := CriticalHead.lambda_of_body (CriticalHead.lambda_of_body (CriticalHead.lambda_of_body two))
  exact CriticalHead.common_context (m := program) (n := 0) closed (by decide)

example : ¬ F1.FirstContext [Rigid.high] := F1.no_high_context

#print axioms source
#print axioms lowered

end FreeOperandOrderTwoReview
