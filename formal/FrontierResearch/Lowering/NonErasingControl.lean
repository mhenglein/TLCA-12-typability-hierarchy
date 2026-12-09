import FrontierResearch.Lowering.SingleRedex
import FrontierResearch.Lowering.PointwiseSelfApplication

/-! A closed test for the proposed non-erasing use of a discarded argument.
It already fails unconditional reflection when the extra function has an
explicit closed, non-erasing inhabitant. -/
namespace FrontierResearch.Lowering.NonErasingControl

open Problem5 Problem5.Omega PointwiseSelfApplication

/-- Look for the chosen variable, increasing its index under a binder. -/
def uses (index : Nat) : Term → Bool
  | .var i => i == index
  | .lam body => uses (index+1) body
  | .app f u => uses index f || uses index u

/-- In a λI term each abstraction uses the variable it introduces. -/
def nonErasing : Term → Bool
  | .var _ => true
  | .lam body => uses 0 body && nonErasing body
  | .app f u => nonErasing f && nonErasing u

/-- ((λz.δ) I) δ has a single contraction to δ δ. -/
def original : Term := .app (.app (.lam delta) Term.identity) delta

/-- λc.((λz.c δ z) I) δ uses the replacement at the only erased binder. -/
def translated : Term :=
  .lam (.app (.app (.lam (.app (.app (.var 1) delta) (.var 0))) Term.identity) delta)

/-- λf.λx.λg.f (g x) gives a concrete value for c. -/
def composition : Term := .lam (.lam (.lam (.app (.var 2) (.app (.var 0) (.var 1)))))

private abbrev D : Ty := .arr U U
/-- With D = U → U the helper takes D, U and D, then returns U. -/
def helperType : Ty := .arr D (.arr U (.arr D U))

private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kd : F1.HasKind [] D .star := .arr ku ku
private theorem kh : F1.HasKind [] helperType .star := .arr kd (.arr ku (.arr kd ku))

private theorem deltaAt (g : List Ty) : F1.HasType [] g delta D := by
  have x : F1.HasType [] (U :: g) (.var 0) U := .var rfl ku
  exact .lam ku (.app (.inst x ku) x)

theorem composition_typing : F1.HasType [] [] composition helperType :=
  .lam kd (.lam ku (.lam kd
    (.app (.var (i := 2) rfl kd) (.app (.var rfl kd) (.var (i := 1) rfl ku)))))

theorem translated_typing : F1.HasType [] [] translated (.arr helperType U) := by
  have ident : F1.HasType [] [helperType] Term.identity U :=
    .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have c : F1.HasType [] [U, helperType] (.var 1) helperType := .var rfl kh
  exact .lam kh (.app (.app (.lam ku (.app (.app c (deltaAt _)) (.var rfl ku))) ident) (deltaAt _))

theorem original_not_typable : ¬ F1.Typable original := by
  rintro ⟨d, g, t, hd, wf, h⟩
  have step : Subject.Step original omega := .left (.beta _ _)
  exact HeadNormalization.loop_not_typable
    ⟨d, g, t, hd, wf, SubjectPreservation.typing_step h wf step⟩

/-- Even supplying the helper by a closed non-erasing term leaves the
translation typable while the original program has no F₁ typing. -/
theorem unrestricted_helper_fails :
    nonErasing original = false ∧ SingleRedex.freeWidth original = 0 ∧
    nonErasing (.app translated composition) = true ∧
    SingleRedex.freeWidth (.app translated composition) = 0 ∧
    F1.HasType [] [] (.app translated composition) U ∧ ¬ F1.Typable original :=
  ⟨rfl, rfl, rfl, rfl, .app translated_typing composition_typing, original_not_typable⟩

end FrontierResearch.Lowering.NonErasingControl
