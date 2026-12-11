import FrontierResearch.Lowering.ForwardingBoundary

/-! Check the quantifiers of the forwarding criterion with one inhabited
payload and a divergent control that still contracts to identity. -/
namespace FrontierResearch.Lowering.ReviewForwarding
open Problem5 Problem5.Omega ForwardingBoundary

private abbrev u := Rigid.unitTy
private abbrev loop := Term.app Term.selfApp Term.selfApp

example : Subject.Steps (discard Term.identity) Term.identity ∧
    HasType [] [] (discard Term.identity) u ∧ F1.HasType [] [] (discard Term.identity) u := by
  have idLow : F1.HasType [] [] Term.identity u := F1.polymorphicIdentity
  exact ⟨discard_steps _,discard_source (F1.Embedding.hasType_embed idLow),
    (discard_iff (by decide)).mpr ⟨[],[],u,trivial,by simp,idLow⟩⟩

example : Subject.Steps (discard loop) Term.identity ∧ ¬ F1.HasType [] [] (discard loop) u := by
  refine ⟨discard_steps _,?_⟩
  intro bad
  exact HeadNormalization.loop_not_typable ((discard_iff (by decide)).mp bad)

-- One atom suffices for every caller type, including genuinely open ones.
example {m : Term} (atAtom : F1.HasType [.star] [.var 0] m (.var 0)) :
    F1.HasType [Rigid.unary,.star] [.app (.var 0) (.var 1)] m (.app (.var 0) (.var 1)) :=
  (fresh_iff m).mp atAtom _ _ (.app (.var rfl) (.var rfl))

-- The right side asks about just this family and an exact type. The left
-- side permits open programs and an arbitrary new first-order typing.
example :
    (∀ m, Omega.Typable m → F1.Typable m) ↔
      ∀ {v a}, HasType [] [] v a → F1.HasType [] [] (discard v) u :=
  collapse_iff_discard

end FrontierResearch.Lowering.ReviewForwarding
