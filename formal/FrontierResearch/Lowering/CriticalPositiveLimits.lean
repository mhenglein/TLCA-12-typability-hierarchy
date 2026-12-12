import FrontierResearch.Lowering.CriticalPositiveCall
import FrontierResearch.Lowering.CriticalTwoSteps
import FrontierResearch.Lowering.ParallelHead
import FrontierResearch.Problem5.F1.Embedding

/-! Limits of the unconditional theorems. Each example has a short
path to normal form and also a path with an infinite continuation.
Consequently none of these examples can separate Fω from F₁. -/
namespace FrontierResearch.Lowering.CriticalPositiveLimits

open Problem5 Problem5.Omega Subject SingleRedex FixedOperator ProbeSingleStep

private abbrev I := Term.identity
private abbrev D := Term.selfApp
private abbrev x := Term.var 0
private abbrev xx := Term.app x x
private abbrev loop := Term.app D D

private theorem noLoop (h : TermCandidates.Strong m) : ¬ Step m m := by
  induction h with
  | intro _ _ ih => exact fun s => ih _ s s

private theorem reject (path : Steps m z) (again : Step z z) :
    ¬ Omega.Typable m ∧ ¬ F1.Typable m := by
  have bad : ¬ Omega.Typable m := by
    rintro ⟨d,g,t,wf,h⟩
    exact noLoop (OmegaNormalization.strong (SpliceOmega.typing_steps h wf path) wf) again
  exact ⟨bad,fun h => bad (F1.Embedding.typable_embed h)⟩

private theorem repeats : Step loop loop := .beta xx D

/-- The first contraction erases Δ Δ. The second uses its argument. -/
theorem erase_first :
    ∃ m n b v c a, Hit b v m n ∧ occurrences 0 b = 0 ∧
      Hit c a n Term.identity ∧ 0 < occurrences 0 c ∧
      ¬ Omega.Typable m ∧ ¬ F1.Typable m := by
  let m := Term.app (.app (.lam I) loop) I
  have again : Step m m := .left (.right repeats)
  exact ⟨m,.app I I,I,loop,x,I,.left .beta,rfl,.beta,by decide,reject (.refl _) again⟩

/-- The first contraction duplicates Δ. Only the second erases. -/
theorem erase_second :
    ∃ m n b v c a, Hit b v m n ∧ 0 < occurrences 0 b ∧
      Hit c a n Term.identity ∧ occurrences 0 c = 0 ∧
      ¬ Omega.Typable m ∧ ¬ F1.Typable m := by
  let m := CriticalTwoSteps.test xx D
  let n := CriticalTwoSteps.discard loop
  have top : Step m n := .beta (CriticalTwoSteps.discard xx) D
  have again : Step n n := .right repeats
  exact ⟨m,n,CriticalTwoSteps.discard xx,D,I,loop,.beta,by decide,.beta,rfl,
    reject (.cons top (.refl _)) again⟩

private abbrev u := Term.lam D
private abbrev b := Term.app x (.app xx xx)
private abbrev bad := Term.app (.lam b) u
private abbrev pair := Term.app u u

/-- b = x ((x x) (x x)), u = λ_.Δ. The two inner calls develop to Δ.
An unrestricted final erasure hides the resulting Δ Δ.
This example fails the Fω premise, leaving source-typed erasure open. -/
theorem unrestricted :
    ∃ b u w, redexes b = 0 ∧ redexes u = 0 ∧ freeWidth (.app (.lam b) u) = 0 ∧
      ParallelHead.Round (inst b u) w ∧ Steps (.app (.lam b) u) w ∧ redexes w = 0 ∧
      ¬ Omega.Typable (.app (.lam b) u) ∧ ¬ F1.Typable (.app (.lam b) u) := by
  have small : ParallelHead.Round pair D := .beta (.refl D) (.refl u)
  have full : ParallelHead.Round (inst b u) D :=
    .beta (.refl D) (.app small small)
  have top : Step bad (.app u (.app pair pair)) := .beta b u
  have inner : Step pair D := .beta D u
  have path : Steps bad (.app u loop) :=
    .cons top (.cons (.right (.left inner)) (.cons (.right (.right inner)) (.refl _)))
  exact ⟨b,u,D,rfl,rfl,rfl,full,.cons top full.steps,rfl,reject path (.right repeats)⟩

end FrontierResearch.Lowering.CriticalPositiveLimits
