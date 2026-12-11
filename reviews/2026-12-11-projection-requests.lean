import FrontierResearch.Lowering.ProjectionRequests
import FrontierResearch.Lowering.PartialProjectionConflict

namespace ProjectionRequestsReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering

private abbrev U := Rigid.unitTy
private abbrev bot := FreeHeadLowering.bottom
private abbrev bare := PartialProjectionConflict.bare
private abbrev K := Term.kestrel
private theorem ku : F1.HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kb : F1.HasKind d bot .star := .all (.var rfl)
private theorem idU : F1.HasType d g Term.identity U :=
  .gen (.lam (.var rfl) (.var rfl (.var rfl)))

-- b = λy.h x ((x y) I). After head substitution, instantiate the partially
-- applied K at a genuine type binder before giving it the second argument.
private def body : Term := .lam (.app (.app (.var 2) (.var 1))
  (.app (.app (.var 1) (.var 0)) Term.identity))

private theorem middle : F1.HasType [] [U,bot] (.app K (.var 0))
    (.all .star (.arr (.var 0) U)) :=
  .gen (.app (.lam ku (.lam (.var rfl) (.var (i := 1) rfl ku))) (.var rfl ku))

theorem actual_reduct : F1.HasType [] [bot]
    (Splice.apps (Subject.inst body K) [Term.identity]) U := by
  have bareUse : F1.HasType [] [U,bot] K bare := PartialProjectionConflict.individual.1
  have kind := F1.Boundary.typing_is_proper bareUse
  have fn : F1.HasType [] [U,bot] (.var 1) (.arr bare (.arr U U)) :=
    .inst (.var rfl kb) (.arr kind (.arr ku ku))
  have full : F1.HasType [] [U,bot] (.app (.app K (.var 0)) Term.identity) U :=
    .app (.inst middle ku) idU
  exact .app (.lam ku (.app (.app fn bareUse) full)) idU

example : FixedOperator.occurrences 0 body = 2 ∧ ProjectionRequests.count 0 body = 1 := ⟨rfl,rfl⟩

/-- Restore the whole program at the same U, with the same outer argument. -/
theorem restored : F1.HasType [] [bot]
    (Splice.apps (.app (.lam body) K) [Term.identity]) U :=
  ProjectionRequests.restore (n := 1) trivial (by decide) actual_reduct

-- The discarded argument still contains a bare request. The two full heads
-- disappear even though one is nested inside the selected argument of another.
private def nested : Term := .app (.app (.var 0) (.app (.app (.var 0) Term.identity) Term.identity)) (.var 0)

example : FixedOperator.occurrences 0 nested = 3 ∧ ProjectionRequests.count 0 nested = 1 := ⟨rfl,rfl⟩
example : ProjectionRequests.count 0 (.app (.var 0) Term.identity) = 1 := rfl
example : ProjectionRequests.count 0 (.app (.app (.var 1) (.var 0)) (.app (.var 0) Term.identity)) = 2 := rfl

-- Both directions of the public equivalence apply to this inhabited instance.
example : ∃ xs, CriticalDemands.Reads 1 (ProjectionDemands.residual 0 body)
    K [] [Term.identity] U xs ∧ CriticalAlignment.ClosedCommon K xs :=
  (ProjectionRequests.exact_iff (n := 1) (d := []) trivial).mp restored

#print axioms actual_reduct
#print axioms restored
#print axioms ProjectionRequests.exact_iff

end ProjectionRequestsReview
