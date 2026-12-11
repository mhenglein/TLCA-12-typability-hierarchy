import FrontierResearch.Lowering.FreeOperand
import FrontierResearch.Lowering.LeadingBinders

/- An independent client uses actual terms and contexts. No project proof
assumes a variable of a closed, empty type has a closed inhabitant. -/
namespace FreeOperandReview

open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering FreeOperand

private abbrev bot := FreeHeadLowering.bottom
private abbrev unary := Kind.arr .star .star
private abbrev higher := Ty.all unary (.all .star (.app (.var 1) (.var 0)))

-- The two forall-rules and the type-operator head must all be covered.
-- The term variable inhabits the actual judgment in the displayed context.
example : ∃ a b, F1.HasType [] [higher] (.var 0) (.arr a b) := by
  have scheme : F1.HasKind [] higher .star := .all (.all (.app (.var rfl) (.var rfl)))
  exact at_arrow (.var rfl scheme : F1.HasType [] [higher] (.var 0) higher)

private theorem var_ok (i : Nat) : F1.Typable (.var i) := CriticalHead.free_spine i [] (by simp)

-- The same free head may be both an operator and part of its argument;
-- the open variables of the two children need not be disjoint.
example : F1.Typable (.app (.var 7) (.app (.var 7) (.var 9))) := by
  exact (app_iff rfl).mpr ⟨var_ok 7, (app_iff rfl).mpr ⟨var_ok 7, var_ok 9⟩⟩

-- One fewer lambda than actual arguments still suffices. Supply a list
-- longer than the whole leading prefix, with a repeated free argument.
example (h : F1.Typable (LeadingBinders.opened 1 b u)) :
    F1.Typable (Splice.apps (.app (.lam (LeadingBinders.bind 1 b)) u) [.var 9, .var 9, .var 4]) := by
  apply (spine_iff (by simp [FreeHeadLowering.freeHead])).mpr
  exact ⟨LeadingBinders.rebind h, by simp [var_ok]⟩

private def twice : Term := .app (.app (.var 1) (.var 0)) (.var 0)

/-- A non-free-headed argument can work even when its first beta step
duplicates an open term. The endpoint is h z z. -/
theorem duplicated : AtBottom (.app (.lam twice) (.var 7)) := by
  have endpoint : F1.Typable (Subject.inst twice (.var 7)) :=
    CriticalHead.free_spine 0 [.var 7,.var 7] (by simp [var_ok])
  exact expand (vs := []) (by decide) (var_ok 7) (free_at_bottom rfl endpoint)

-- An extra once-used reduction can precede that genuinely duplicating step.
example (hf : F1.Typable f) :
    F1.Typable (.app f (.app Term.identity (.app (.lam twice) (.var 7)))) := by
  apply apply_at_bottom _ hf
  exact linear (.cons (.beta (.var 0) _ rfl) (.refl _)) duplicated

-- Supply the receiver K to the local parameter h. Both x's in λh.h x x
-- survive the usual occurrence count, and there is a trailing argument.
private def localPair : Term := .lam (.app (.app (.var 0) (.var 1)) (.var 1))
private abbrev receiver := Ty.arr bot (.arr bot bot)
private theorem kb : F1.HasKind [] bot .star := .all (.var rfl)

theorem two_local_demands :
    FreeArgumentDemands.count 0 localPair = 2 ∧
    AtBottom (Splice.apps (.app (.lam localPair) (.var 0)) [Term.kestrel]) := by
  have kr : F1.HasKind [] receiver .star := .arr kb (.arr kb kb)
  have h : F1.HasType [] [receiver,bot] (.var 0) receiver := .var rfl kr
  have z : F1.HasType [] [receiver,bot] (.var 1) bot := .var rfl kb
  have rx : F1.HasType [] [bot] Term.kestrel receiver := .lam kb (.lam kb (.var rfl kb))
  have red : AtBottom (Splice.apps (Subject.inst localPair (.var 0)) [Term.kestrel]) :=
    ⟨1, .app (.lam kr (.app (.app h z) z)) rx⟩
  exact ⟨rfl, expand_bottom (free_at_bottom rfl (var_ok 0)) red⟩

-- An independently typable closed identity cannot take bottom.
example : F1.Typable Term.identity ∧ ¬ AtBottom Term.identity :=
  ⟨⟨[],[],_,trivial,by simp,F1.polymorphicIdentity⟩, fun h => no_lambda h (.refl _)⟩

#print axioms duplicated
#print axioms two_local_demands
#print axioms FreeOperand.minimal

end FreeOperandReview
