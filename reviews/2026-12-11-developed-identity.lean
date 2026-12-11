import FrontierResearch.Lowering.BareIdentity
import FrontierResearch.Lowering.ParallelIdentity

namespace DevelopedIdentityReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering Subject ParallelHead CriticalDemands

private abbrev U := Ty.all .star (.arr (.var 0) (.var 0))
private abbrev bot := FreeHeadLowering.bottom
private abbrev A := Ty.arr U U
private abbrev I := Term.identity
private abbrev xx := Term.app (.var 0) (.var 0)
private abbrev pair := Term.app xx xx
private abbrev body := Term.app (.app (.var 0) (.var 1)) pair
private abbrev original := Term.app (.lam body) I

private theorem ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
private theorem kb : F1.HasKind [] bot .star := .all (.var rfl)

-- In x z ((x x) (x x)), both bare arguments x really retain types.
-- The supplied derivation ends at U, whereas the conclusion needs bottom.
theorem given : F1.HasType [] [bot] original U := by
  have k := F1.HasKind.arr ku ku
  have x : F1.HasType [] [U,bot] (.var 0) U := .var rfl ku
  have f : F1.HasType [] [U,bot] (.var 0) A := .inst x ku
  have op : F1.HasType [] [U,bot] (.var 0) (.arr A A) := .inst x k
  have z : F1.HasType [] [U,bot] (.var 1) bot := .var rfl kb
  have args : F1.HasType [] [U,bot] pair U := .app (.app op f) (.app f x)
  have expr : F1.HasType [] [U,bot] body U := .app (.app op (.inst z k)) args
  exact .app (.lam ku expr) (.gen (.lam (.var rfl) (.var rfl (.var rfl))))

example : BareIdentity.requiredCount 0 body = 2 := rfl
example : origin original = none := by decide
example : Round (inst body I) (.app (.var 0) (inst pair I)) := by
  change Round (.app (.app I (.var 0)) (inst pair I)) _
  exact .app (.beta .var .var) (.refl _)

theorem restored : F1.HasType [] [bot] original bot :=
  ParallelIdentity.root (i := 0) (by decide) given (by simpa [SubjectPreservation.WellFormed] using kb) (.var rfl kb) kb

example : FreeOperand.AtBottom original :=
  ParallelIdentity.at_bottom (i := 0) (by decide)
    ⟨[],[bot],U,trivial,by simpa using kb,given⟩

#print axioms restored
end DevelopedIdentityReview
