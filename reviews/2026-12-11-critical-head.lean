import FrontierResearch.Lowering.CriticalHead

namespace FrontierResearch.Lowering.ReviewHead
open Problem5 Problem5.Omega Subject FixedOperator SingleRedex CriticalHead

private abbrev U := Rigid.unitTy
private abbrev I := Term.identity
private abbrev selfBody := Term.app (.var 0) (.var 0)
private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))

/-- A real duplicating head redex. Its two occurrences use one declaration:
the left occurrence instantiates it at the type of the right occurrence. -/
theorem duplicating_positive : 2 ≤ occurrences 0 selfBody ∧
    F1.HasType [] [] (.app (.lam selfBody) I) U := by
  have x : F1.HasType [] [U] (.var 0) U := .var rfl ku
  exact ⟨by decide, .app (.lam ku (.app (.inst x ku) x)) F1.polymorphicIdentity⟩

/-- With an open discarded argument and a trailing argument the operator
restoration theorem uses a common context for both original free variables. -/
theorem open_head : F1.Typable (.app (.app (.lam (.var 1)) (.var 1)) (.var 2)) := by
  have varOK (i : Nat) : F1.Typable (.var i) :=
    free_spine i [] (by simp)
  have live := free_spine 0 [.var 2] (by simp [varOK])
  exact head_erasure (b := .var 1) (u := .var 1) (vs := [.var 2]) rfl (varOK 1) live

end FrontierResearch.Lowering.ReviewHead
