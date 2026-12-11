import FrontierResearch.Lowering.BottomObstruction

namespace OneFreeStepReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject CriticalDemands

private abbrev U := Rigid.unitTy
private abbrev bot := FreeHeadLowering.bottom
private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kb : F1.HasKind [] bot .star := .all (.var rfl)
private def xx : Term := .app (.var 0) (.var 0)
private def term : Term := .app (.lam xx) (.var 0)

-- The head of x x is the bound x. Before substitution, the root result is
-- derivably U. After one step both copies of x become the free variable z.
private theorem at_U : F1.HasType [] (context 1) term U := by
  have x : F1.HasType [] [U,bot] (.var 0) U := .var rfl ku
  have z : F1.HasType [] (context 1) (.var 0) U := .inst (.var (a := bot) rfl kb) ku
  exact .app (.lam ku (.app (.inst x ku) x)) z

private theorem wf : SubjectPreservation.WellFormed [] (context 1) :=
  fun _ mem => (List.mem_replicate.mp mem).2 ▸ kb

theorem bound_head : FreeOperand.AtBottom term ∧ FreeArgumentDemands.count 0 xx = 2 :=
  ⟨FreeHeadStep.one_step (m := term) (Step.beta _ _) ⟨[],_,U,trivial,wf,at_U⟩ rfl,rfl⟩

-- The contraction happens inside the left child. The trailing argument shares
-- the free variable and both of its occurrences survive.
theorem below_operator : FreeOperand.AtBottom (.app term (.var 0)) := by
  have z : F1.HasType [] (context 1) (.var 0) U := .inst (.var (a := bot) rfl kb) ku
  have ht := F1.HasType.app (F1.HasType.inst at_U ku) z
  exact FreeHeadStep.one_step (.left (.beta _ _)) ⟨[],_,_,trivial,wf,ht⟩ rfl

-- This checks the ordinary quantifiers of the obstruction theorem at the
-- public entry point, with the unbounded reduction path explicit.
example : (∃ m, F1.Typable m ∧ (∃ w, Steps m w ∧ FreeHeadLowering.freeHead 0 w = true) ∧
      ¬ FreeOperand.AtBottom m) ↔ ∃ b u vs, BottomObstruction.Failure b u vs :=
  BottomObstruction.failure_iff

#print axioms bound_head
#print axioms below_operator
#print axioms BottomObstruction.failure_iff
end OneFreeStepReview
