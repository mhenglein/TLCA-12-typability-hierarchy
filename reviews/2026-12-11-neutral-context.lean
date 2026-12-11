import FrontierResearch.Lowering.NeutralContext

namespace C164Review

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject TermCandidates FreeHeadLowering CriticalDemands

private abbrev U := Rigid.unitTy

private theorem ku : HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))

private theorem contextSelf : Omega.Typable (.app (.var 0) (.var 0)) := by
  refine ⟨[], [U], U, ?_, ?_⟩
  · intro t ht
    rcases List.mem_singleton.mp ht with rfl
    exact ku
  · exact .app (.inst (.var rfl ku) ku) (.var rfl ku)

private theorem freeVar : F1.Typable (.var 1) :=
  CriticalHead.free_spine 1 [] (by simp)

private theorem idTyped : F1.Typable Term.identity :=
  ⟨[], [], _, trivial, by simp, F1.polymorphicIdentity⟩

private theorem computedFree : F1.Typable (.app Term.identity (.var 1)) := by
  exact FreeOperand.apply_at_bottom (FreeOperand.free_at_bottom rfl freeVar) idTyped

-- A free variable is an inhabited endpoint.  Filling x x with it is strongly
-- normalizing, even though the source context only knows x : U.
example : Strong (Subject.inst (.app (.var 0) (.var 0)) (.var 1)) := by
  exact NeutralContext.fill_typable contextSelf freeVar (.refl _) (by decide)

-- The same theorem handles a genuinely computed operand: (λz.z) y → y.
example : Strong (Subject.inst (.app (.var 0) (.var 0)) (.app Term.identity (.var 1))) := by
  apply NeutralContext.fill_typable contextSelf computedFree
  · exact .cons (.beta (.var 0) (.var 1)) (.refl _)
  · decide

#print axioms NeutralContext.least_iff_free
#print axioms NeutralContext.fill_typable

-- A free-head reduct alone is insufficient. The erased operand Ω can step
-- to itself indefinitely, so this term is outside the least candidate.
private def loop : Term := .app Term.selfApp Term.selfApp
private def erased : Term := .app (.lam (.var 1)) loop
private theorem no_self (sn : Strong v) : ¬ Step v v := by
  induction sn with
  | intro v _ ih => exact fun step => ih v step step

theorem weak_only : Steps erased (.var 0) ∧ ¬ least.holds erased := by
  have loopStep : Step loop loop := .beta _ _
  exact ⟨.cons (.beta _ _) (.refl _), fun holds => no_self (least.strong holds) (.right loopStep)⟩

#print axioms weak_only

end C164Review
