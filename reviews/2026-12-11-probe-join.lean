import FrontierResearch.Lowering.ProbeJoin

namespace ProbeJoinReview
open FrontierResearch FrontierResearch.Problem5 FrontierResearch.Problem5.Omega
open FrontierResearch.Lowering ProbeRequests ProbeRealization CriticalDemands DomainProbe
private abbrev un := Kind.arr .star .star
private abbrev r := [Kind.star,un]
private abbrev f (i j : Nat) := Ty.app (.var i) (.var j)
private abbrev A := Ty.all .star (row r (f 3 0) (f 1 2) (f 1 0) (.var 0))
private abbrev B := Ty.all un (.all .star (row r (f 5 4) (.var 4) (f 3 0) (f 1 0)))

private theorem a : Request r [] A := .all (.arrow ⟨inferInstance,inferInstance,trivial⟩
  (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))
  (.app (.var rfl) (.var rfl)) (.var rfl))
private theorem b : Request r [] B := .all (.all (.arrow ⟨inferInstance,inferInstance,trivial⟩
  (.app (.var rfl) (.var rfl)) (.var rfl)
  (.app (.var rfl) (.var rfl)) (.app (.var rfl) (.var rfl))))

-- A binds Z. B binds a unary K and X, used in the input and output.
-- The different first kinds preclude mere conversion.
example : ¬ Conv A B := by
  intro eq
  cases (NormalInversion.all_parts eq).1

theorem dependent : Common 1 subject [A,B] := by
  obtain ⟨p,req,l,u⟩ := ProbeJoin.join a b
  refine ⟨p,of_request req,?_⟩
  intro t mem
  simp at mem
  rcases mem with rfl | rfl
  · exact l
  · exact u

-- Both derivations end with a conversion, and the requests are swapped.
private abbrev beta (t : Ty) := Ty.app (.abs .star (.var 0)) t
private theorem expand (h : Request r [] t) : Request r [] (beta t) := by
  have k := F1.Boundary.typing_is_proper (of_request h)
  exact .conv h (.sym (.beta (.var rfl) k k))

example : ∃ p, Request r [] p ∧ Serves p (beta B) ∧ Serves p (beta A) :=
  ProbeJoin.join (expand b) (expand a)

#print axioms dependent
end ProbeJoinReview
