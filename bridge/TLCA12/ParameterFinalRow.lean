import TLCA12.ParameterEdge

/-! The last stage takes all rows directly from a list of binary registers.
The shift wraps by a selector carry. The other substitution is identity. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Stage

def terminal (a : Nat) (P : Nat → Col V (a+1)) : Stage V a 0 :=
  ⟨fun p => initial a (P p),fun p d => rim d a (part (P p) d)⟩

theorem terminal_face (P : Nat → Col V (a+1)) (l : p < L) (d : Bool) :
    (terminal a P).atEnd L p d = rim d a (part (P p) d) := by
  rw [atEnd,ite_eq_right (Nat.ne_of_lt l)]
  split
  · exact initial_view _ _ _
  · rfl

theorem terminal_flow (r : a+1 < L) (P : Nat → Col V (a+1)) (s : KSub V V)
    (step : ∀ p < L, (P p).sub s =
      if p+1 < L then P (p+1) else carry (a+1) (P 0)) :
    (terminal a P).Flow L s KSub.identity := by
  constructor
  · intro p l
    change (Live a 0).near ((Live a 0).sub (initial a (P p)) s)
      ((Live a 0).sub (initial a (P (p+1))) KSub.identity)
    rw [initial_sub,initial_sub,Con.sub_id,step _ (by omega),ite_eq_left (by omega)]
    exact Bundle.refl _ _
  · intro p l d
    rw [terminal_face _ l,rim_sub,part_sub,step _ l]
    by_cases u : p+1 < L
    · rw [ite_eq_left u,terminal_face _ u,rim_sub,Con.sub_id]
      exact Bundle.refl _ _
    · have e : p+1 = L := by omega
      rw [ite_eq_right u,atEnd,ite_eq_left e]
      change (Row a).near _ ((Row a).sub (view a 0 true d (initial a (P 0))) KSub.identity)
      rw [view_sub,initial_sub,Con.sub_id]
      exact Bundle.symm (right_view _ _ _)

theorem terminal_ok (P : Nat → Col V (a+1)) (o : ∀ p < L, (P p).Fits 2)
    (u : ∀ p < L, size (P p) = 1) :
    (terminal a P).Small (a+1) (6*(a+1)+1) L := by
  intro p l
  have q := rim_price false (Nat.le_refl _) (o p l)
  have w (d : Bool) := rim_price d (by omega : a ≤ a+1)
    (part_ok (o p l) (Nat.le_refl _) d)
  refine ⟨?_,?_,?_⟩
  · change (Live a 0).fits _ _ (initial a (P p))
    rw [initial_rim]
    exact Bundle.raise q (by rw [u _ l];omega)
  · exact Bundle.raise (w false) (by rw [part_size,u _ l];omega)
  · exact Bundle.raise (w true) (by rw [part_size,u _ l];omega)

end Stage

end TLCA12.Offset.Pattern.Parameter.Motion
