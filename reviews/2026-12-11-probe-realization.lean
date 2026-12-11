import FrontierResearch.Lowering.ProbeRealization
import FrontierResearch.Lowering.FreeHeadConflict

namespace ProbeRealizationReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering DomainProbe FreeHeadLowering ProbeRequests ProbeRealization

private abbrev un := Kind.arr .star .star
private abbrev r := [Kind.star,un]
private abbrev f (i j : Nat) := Ty.app (.var i) (.var j)
private abbrev inp := Ty.all un (.all .star (
  .arr (.all un (.all .star (.arr (f 3 0) (f 1 2)))) (f 1 0)))

-- ∀Z. (∀F X. (∀G Y. F Y → G X) → F X) → Z
-- Both inner lists are live. In the innermost scope the slots are Y G X F Z.
theorem crossed : F1.HasType [] [bottom] subject (.all .star (.arr inp (.var 0))) := by
  have h : Request r [.star] (.arr inp (.var 0)) :=
    .arrow ⟨inferInstance,inferInstance,trivial⟩
      (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))
      (.app (.var rfl) (.var rfl)) (.var rfl)
  exact of_request (.all h)

-- Check the earlier boundary Q and the original P by the new route.
example : F1.HasType [] [bottom] subject FreeHeadConflict.Q := by
  have h : Request [.star] [.star] (row [.star] (.var 2) (.var 2)
      (.all .star (.arr (.var 2) (.var 2))) (.all .star (.arr
        (.all .star (.arr (.var 2) (.var 2))) (.all .star (.arr (.var 2) (.var 2)))))) :=
    .arrow ⟨inferInstance,trivial⟩ (.var rfl) (.var rfl) (.all (.arr (.var rfl) (.var rfl)))
      (.all (.arr (.all (.arr (.var rfl) (.var rfl))) (.all (.arr (.var rfl) (.var rfl)))))
  exact of_request (.all h)

example : F1.HasType [] [bottom] subject P := by
  have a : F1.HasKind [.star] (.var 0) .star := .var rfl
  have j := F1.HasKind.arr a a
  exact .gen (at_row (r := []) trivial a a j (.arr j j))

-- An outer type redex is allowed. The result remains this exact type.
example : F1.HasType [] [bottom] subject (.app (.abs .star (.var 0)) P) := by
  have a : F1.HasKind [.star] (.var 0) .star := .var rfl
  have j := F1.HasKind.arr a a
  have pure : Request [] [] P := .all (.arrow trivial a a j (.arr j j))
  have kp := F1.Boundary.typing_is_proper positive
  exact of_request (.conv pure (.sym (.beta (.var rfl) kp kp)))

#print axioms crossed
#print axioms FrontierResearch.Lowering.ProbeRealization.of_request
end ProbeRealizationReview
