import FrontierResearch.Lowering.DomainProbe

namespace DomainProbeReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering DomainProbe ParallelHead FreeHeadLowering
open Subject

private abbrev x := Term.var 0
private abbrev I := Term.lam x
private abbrev G := Term.lam (.app (.lam (.var 1)) (.app x x))
private abbrev D := Term.lam (.app (.lam (.var 1)) (.app x I))
private abbrev b := Term.app x (.app (.var 1) (.app x D))
private abbrev N := Term.app (.lam b) G

example : N = subject := rfl
example : origin N = none := rfl
example : F1.HasType [] [bottom] N P := positive
example : Round N (.app I (.app x (.app I D))) := by
  have erase : Round G I := .lam (.beta .var (.refl _))
  exact .beta (.refl b) erase
example : Round (.app I (.app x (.app I D))) (.app x D) :=
  .beta .var (.app .var (.beta .var (.refl _)))

-- A polymorphic identity result is also impossible, in every well-formed
-- context. The first example from #148 has exactly this type.
theorem no_identity (wf : ∀ t ∈ g, HasKind d t .star) :
    ¬ HasType d g N (.all .star (.arr (.var 0) (.var 0))) := by
  intro h
  have shape := DomainProbe.result h wf
  have core : CallDichotomy.Form nested (.arr (.var 0) (.var 0)) :=
    CallDichotomy.strip [.star] shape
  have stable : CallDichotomy.Stable nested :=
    ⟨fun a s => CallDichotomy.Form.sub a CallDichotomy.ends_stable s,
     fun a cv _ => CallDichotomy.Form.conv a cv⟩
  exact CallDichotomy.no_rigid .var (core.ends stable)

-- The disjointness condition is essential. Two substitutions at
-- the very same slot can both create arrows from a variable.
example : let s : Nat → Ty := fun _ => .arr bottom bottom
    CallDichotomy.Ends ((Ty.var 0).subst s) ∧ ¬ CallDichotomy.Ends (.var 0) :=
  ⟨.arrow trivial .refl,CallDichotomy.no_rigid .var⟩

#print axioms no_identity
end DomainProbeReview
