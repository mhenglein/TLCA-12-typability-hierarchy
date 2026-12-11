import FrontierResearch.Lowering.GuardScheme

namespace BottomCounterexampleReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering FreeHeadLowering Subject

private abbrev x := Term.var 0
private abbrev G := Term.lam (.app (.lam (.var 1)) (.app x x))
private abbrev I := Term.lam x
private abbrev b := Term.app x (.app (.var 1) (.app x I))
private abbrev M := Term.app (.lam b) G
private abbrev v := Term.app x (.app G I)
private abbrev U := Ty.all .star (.arr (.var 0) (.var 0))
private theorem kb : F1.HasKind [] bottom .star := .all (.var rfl)
private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))

example : M = CallDichotomy.program := rfl
example : Step M (.app G v) := .beta b G
example : Step (.app G v) (.app (.lam (.app (.var 1) (.app G I))) (.app v v)) :=
  .beta (.app (.lam (.var 1)) (.app x x)) v
example : Step (.app (.lam (.app (.var 1) (.app G I))) (.app v v)) v :=
  .beta (rename Nat.succ v) (.app v v)
example : freeHead 0 v = true := rfl

-- Rebuild the positive side with a different declaration for z.
theorem another_context : F1.HasType [] [.arr U U] M U := by
  have f : F1.HasType [] [.arr U U,.arr U U] x (.arr U U) := .var rfl (.arr ku ku)
  have z : F1.HasType [] [.arr U U,.arr U U] (.var 1) (.arr U U) := .var rfl (.arr ku ku)
  have a : F1.HasType [] [U,.arr U U] x U := .var rfl ku
  have op : F1.HasType [] [U,.arr U U] x (.arr U U) := .inst a ku
  have i : F1.HasType [] [.arr U U,.arr U U] I U := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  exact .app (.lam (.arr ku ku) (.app f (.app z (.app f i))))
    (.lam ku (.app (.lam ku (.var rfl ku)) (.app op a)))

theorem excluded (d : List Kind) (g : List Ty) (wf : ∀ t ∈ g, HasKind d t .star) :
    ¬ HasType d g M (.all .star (.var 0)) :=
  fun typed => CallDichotomy.not_bottom (CallDichotomy.result typed rfl wf)

example : BottomObstruction.Failure b G [] := BottomCounterexample.failure

-- The program itself never reaches a lambda. Still, two copies of M
-- can be combined at the exact result of the reduced application.
private abbrev twice := Term.app x x
theorem restored : F1.HasType [] [bottom] (.app (.lam twice) M) U := by
  have atU := BottomCounterexample.positive
  have func : F1.HasType [] [bottom] M (.arr U U) := .inst atU ku
  have red : F1.HasType [] [bottom] (inst twice M) U := .app func atU
  exact UniversalRequests.restore (n := 1) (b := twice) (vs := []) trivial GuardScheme.universal red

-- The other branch of the classification is inhabited as well.
example : CriticalDemands.Serves bottom bottom := .var rfl kb

#print axioms another_context
#print axioms excluded
#print axioms restored
end BottomCounterexampleReview
