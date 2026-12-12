import FrontierResearch.Problem5.F1.Embedding
import FrontierResearch.Lowering.CriticalTwoSteps

namespace TwoStepsReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Lowering
open CriticalSpine CriticalTwoSteps Subject SingleRedex

private abbrev U := Rigid.unitTy
private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev x := Term.var 0
private abbrev xx := Term.app x x
private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))

-- Moving the trailing h under x creates a new redex. The shift keeps h free.
private abbrev k := Term.lam (.var 1)
private abbrev moved := inside k [x]
private abbrev call := Term.app (.lam moved) I
private abbrev original := Term.app (.app (.lam k) I) x

example : moved = .app k (.var 1) := rfl
example : redexes original = 1 ∧ redexes call = 2 := by decide
example : inst moved I = .app (.lam I) x := contract k I [x]

theorem both : F1.Typable original ∧ Omega.Typable call := by
  have hi : F1.HasType [] [U] I U := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
  have h : F1.HasType [] [U] call U := .app
    (.lam ku (.app (.lam ku (.var rfl ku)) (.var rfl ku))) hi
  have low : F1.Typable call := ⟨[],[U],U,trivial,by simpa using ku,h⟩
  have before := CriticalSpine.reflect (b := k) (u := I) (vs := [x]) low
  exact ⟨before,CriticalSpine.source (F1.Embedding.typable_embed before)⟩

-- Identical two-step outcomes, opposite typing answers.
theorem positive : F1.Typable (test xx I) := by
  have v : F1.HasType [] [U] x U := .var rfl ku
  exact first_iff.mpr ⟨[],[],U,trivial,by simp,
    .app (.lam ku (.app (.inst v ku) v)) F1.polymorphicIdentity⟩

theorem negative : ¬ F1.Typable (test xx D) :=
  fun h => HeadNormalization.loop_not_typable (first_iff.mp h)

theorem both_orders (u : Term) :
    Step (test xx u) (discard (.app u u)) ∧ Step (discard (.app u u)) I ∧
    Step (test xx u) (.app (.lam I) u) ∧ Step (.app (.lam I) u) I :=
  paths xx u

-- This bad F₁ example also fails the source and criticality hypotheses.
private theorem irreflexive {m : Term} (h : TermCandidates.Strong m) : ¬ Step m m := by
  induction h with
  | intro _ _ ih => exact fun s => ih _ s s

theorem no_source : ¬ Omega.Typable (test xx D) := by
  intro h
  obtain ⟨_,_,_,wf,typed⟩ := source_iff.mp h
  have acc := OmegaNormalization.strong typed wf
  have self : Step (.app D D) (.app D D) := .beta xx D
  exact irreflexive acc self

theorem no_critical : ¬ CriticalHead.Critical (test xx D) :=
  fun h => HeadNormalization.loop_not_typable
    (FixedResultReduction.argument_typable (h.smaller _ (.step (paths xx D).1)))

-- The non-erasing path in Q179 creates a redex. One parallel round misses it.
example : Step (.app D I) (.app I I) ∧ Step (.app I I) I :=
  ⟨.beta xx I,.beta x I⟩
example : NormalHead.normalDevelopment (.app D I) = none := by decide

#print axioms both
#print axioms positive
#print axioms negative
#print axioms no_source
#print axioms no_critical
#print axioms CriticalSpine.root
#print axioms CriticalTwoSteps.critical_iff
#print axioms CriticalTwoSteps.two_iff
#print axioms CriticalTwoSteps.collapse_iff
end TwoStepsReview
