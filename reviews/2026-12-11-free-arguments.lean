import FrontierResearch.Lowering.SaturatedCalls
import FrontierResearch.Lowering.NormalHead

namespace FreeArgumentsReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega FrontierResearch.Lowering
open Subject SaturatedCalls.Mixed

private abbrev bot := FreeHeadLowering.bottom
private abbrev U := Rigid.unitTy
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev P := Ty.arr U U

-- λz.(I I) y, with y free. It is a lambda, contains a redex and depends on the surrounding context.
private abbrev operand := Term.lam (.app (.app I I) (.var 1))
-- λz.h x x below the head binder for x. Both copies shift beneath z.
private abbrev body := Term.lam (.app (.app (.var 2) (.var 1)) (.var 1))

private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem identityU : F1.HasType d g I U := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
private theorem operandP : F1.HasType [] [bot] operand P := by
  have ii : F1.HasType [] [U,bot] (.app I I) U := .app (.inst identityU ku) identityU
  have y : F1.HasType [] [U,bot] (.var 1) U := .inst (.var (a := bot) rfl (.all (.var rfl))) ku
  exact .lam ku (.app (.inst ii ku) y)

-- This typing is built directly from the reduct, including both shifted open copies.
private theorem reduct : F1.HasType [] [bot] (inst body operand) (.arr U U) := by
  have arg := SubjectPreservation.typing_weaken_head operandP U
  have kp := F1.Boundary.typing_is_proper arg
  have h : F1.HasType [] [U,bot] (.var 1) (.arr P (.arr P U)) :=
    .inst (.var (a := bot) rfl (.all (.var rfl))) (.arr kp (.arr kp ku))
  exact .lam ku (.app (.app h arg) arg)

-- After the head step the entire contractum still contains redexes.
example : 0 < SingleRedex.redexes (inst body operand) := by decide
example : NormalHead.normalDevelopment (.app (.lam body) operand) = none := by decide

example : F1.HasType [] [bot] (.app (.lam body) operand) (.arr U U) :=
  (positive_passed_iff (d := []) (n := 1) (vs := []) ((onlyPassed_iff 0 body).mp (by decide)) (by decide) trivial).mpr reduct

private def batch : Nat → Term
  | 0 => .var 1
  | n+1 => .app (batch n) (.var 0)

private theorem batch_ok (n : Nat) : Passed 0 (batch n) ∧ FreeHeadLowering.freeHead 1 (batch n) = true := by
  induction n with
  | zero => exact ⟨.other (by decide),rfl⟩
  | succ n ih => exact ⟨.pass ih.1 ih.2, ih.2⟩

example (n : Nat) (u : Term) (vs : List Term) :
    ¬ CriticalHead.Critical (Splice.apps (.app (.lam (batch n)) u) vs) :=
  passed_never_critical (batch_ok n).1 u vs

-- At zero uses, a typable surviving term can erase a divergent operand.
example : ¬ F1.Typable (.app (.lam I) (.app D D)) := by
  intro bad
  exact HeadNormalization.loop_not_typable
    (((passed_typable_iff (b := I) (vs := []) ((onlyPassed_iff 0 I).mp (by decide))).mp bad).2)

end FreeArgumentsReview
