import FrontierResearch.Lowering.FreeArgumentDemands
import FrontierResearch.Lowering.HeadNormalization

namespace FreeArgumentReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering FreeArgumentDemands CriticalDemands

abbrev U := Rigid.unitTy
abbrev D := Ty.arr U U
abbrev Ktype := Ty.arr D U
private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kd : F1.HasKind [] D .star := .arr ku ku
private theorem kk : F1.HasKind [] Ktype .star := .arr kd ku
private theorem kb : F1.HasKind [] FreeHeadLowering.bottom .star := .all (.var rfl)

-- The open operand is λw.y w. The head body is λk.h x (k x).
-- The free declarations in order are y, h. The occurrence in k x still counts.
def operand : Term := .lam (.app (.var 1) (.var 0))
def body : Term := .lam (.app (.app (.var 3) (.var 1)) (.app (.var 0) (.var 1)))

example : FreeArgumentDemands.count 0 body = 1 ∧ FixedOperator.occurrences 0 body = 2 :=
  ⟨rfl, rfl⟩
example : FreeArgumentDemands.count 0 (.app (.var 0) (.var 0)) = 2 := rfl
example : FreeArgumentDemands.count 0 (.lam (.app (.var 1) (.var 1))) = 2 := rfl
example : FreeArgumentDemands.count 0 (.app (.app (.var 2) (.var 0)) (.var 0)) = 0 := rfl

private theorem supplied : F1.HasType [] (context 2) operand D := by
  have y : F1.HasType [] (U :: context 2) (.var 1) D :=
    .inst (.var (a := FreeHeadLowering.bottom) rfl kb) kd
  exact .lam ku (.app y (.var rfl ku))

private theorem reduct :
    F1.HasType [] (context 2) (Subject.inst body operand) (.arr Ktype U) := by
  have arg := SubjectPreservation.typing_weaken_head supplied Ktype
  have h : F1.HasType [] (Ktype :: context 2) (.var 2) (.arr D (.arr U U)) :=
    .inst (.var (a := FreeHeadLowering.bottom) rfl kb) (.arr kd kd)
  have k : F1.HasType [] (Ktype :: context 2) (.var 0) Ktype := .var rfl kk
  exact .lam kk (.app (.app h arg) (.app k arg))

example : F1.HasType [] (context 2) (.app (.lam body) operand) (.arr Ktype U) :=
  FreeArgumentDemands.restore (n := 2) (vs := []) trivial (by decide) supplied reduct

-- The occurrence of the operand in the reduct also supplies its type directly.
example : F1.HasType [] (context 2) (.app (.lam body) operand) (.arr Ktype U) :=
  FreeArgumentDemands.restore_used (n := 2) (vs := []) trivial (by decide) (by decide) reduct

-- A discarded nonterminating operand witnesses the need for an independent
-- operand typing. Its reduct I still has a closed F₁ type.
abbrev loop : Term := .app Term.selfApp Term.selfApp
example : FreeArgumentDemands.count 0 Term.identity = 0 := rfl
example : F1.HasType [] [] (Subject.inst Term.identity loop) U := F1.polymorphicIdentity
example : ¬ F1.Typable (.app (.lam Term.identity) loop) := by
  intro h
  have pair := (FreeArgumentDemands.typable_iff (b := Term.identity) (u := loop) (vs := [])
    (by decide)).mp h
  exact HeadNormalization.loop_not_typable pair.2

end FreeArgumentReview
