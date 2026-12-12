import FrontierResearch.Lowering.FreshEndoPad

/-! Nonempty prefixes at arrow endpoints and on both sides of an existing
universal. A free type index and a dependent bound index must shift differently. -/
namespace FrontierResearch.Lowering.FreshEndoReview
open Problem5 Problem5.Omega FreshEndoPad

private abbrev unary := Kind.arr .star .star
private def p : Plan where
  endpoint := [.star]
  inner := fun _ => [unary]
  outer := fun _ => [.star]
  ep := ⟨inferInstance, trivial⟩
  inside := fun _ => ⟨inferInstance, trivial⟩
  outside := fun _ => ⟨inferInstance, trivial⟩

-- The outer domain shifts once. Inside the universal, its newly bound
-- variable skips the inserted unary binder and the arrow endpoint binder.
example : tr p (.arr (.var 0) (.all .star (.arr (.var 0) (.var 1)))) =
    .arr (.all .star (.var 1))
      (.all .star (.all .star (.all .star (.all unary
        (.arr (.all .star (.var 2)) (.all .star (.var 5))))))) := rfl

example : F1.HasType [.star] [.all .star (.var 1)] (.var 0) (.var 0) :=
  typing p (g := [.var 0]) (a := .var 0) (.var rfl (.var rfl))

private abbrev u := Ty.all .star (.arr (.var 0) (.var 0))
private theorem ku : F1.HasKind [] u .star := .all (.arr (.var rfl) (.var rfl))

-- An application rather than a literal lambda. Its endomorphism domain is polymorphic.
example : F1.HasType [] [] (.app Term.identity Term.identity)
    (.arr (slot p u) (slot p u)) := by
  have id : F1.HasType [] [] Term.identity (.arr u u) := .lam ku (.var rfl ku)
  exact endo p (.app (.lam (.arr ku ku) (.var rfl (.arr ku ku))) id)

example : F1.HasType [] [] Term.identity (tr p u) := typing p F1.polymorphicIdentity

example : ¬ F1.FirstKind (.arr unary .star) := F1.not_firstKind_order_two

#print axioms FreshEndoPad.typing
#print axioms FreshEndoPad.endo
end FrontierResearch.Lowering.FreshEndoReview
