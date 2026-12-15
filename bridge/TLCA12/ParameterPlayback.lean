import TLCA12.ParameterPace

/-! Follow a whole right column, keeping separate estimates
for the front array and the two side rows. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

namespace Stage
variable {j c : Nat} {X : Stage V a j} {t : KSub V V}

structure Paced (X : Stage V a j) (q L : Nat) (t : KSub V V) : Prop where
  stop : Stops t j
  sizes : ∀ m, Cheap (after t m) (sideBill q m)
  fronts : ∀ m, ∀ p < L, (Live a j).fits q (frontBill q m)
    ((Live a j).sub (X.front p) (after t m))
  sides : ∀ m, ∀ p < L, ∀ d, (Row a).fits q (sideBill q m)
    ((Row a).sub (X.side p d) (after t m))

theorem bundle_id (x : Bundle) (z : x.Val V) : x.sub z KSub.identity = z := by
  induction x with
  | one n => exact Con.sub_id _
  | pair x y v w => exact pair_eq (v _) (w _)

theorem front_base (q m : Nat) : bound q ≤ frontBill q m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => exact Nat.le_trans ih (Nat.le_trans (layer_ge _ _) (Nat.le_add_right _ _))

theorem stationary (o : X.Small q (bound q) L) : X.Paced q L KSub.identity := by
  constructor
  · unfold Stops
    rw [after_id,after_id]
  · intro m
    rw [after_id]
    exact fun ⦃_⦄ _ => side_low _ _
  · intro m p h
    rw [after_id,bundle_id]
    exact Bundle.raise (front_ok o h) (front_base _ _)
  · intro m p h d
    rw [after_id,bundle_id]
    have v : bound q ≤ sideBill q m := Nat.le_trans (front_base _ _) (reading_ge _ _)
    cases d
    · exact Bundle.raise (o p h).2.1 v
    · exact Bundle.raise (o p h).2.2 v

theorem Paced.ends (w : X.Paced q L t) (l : j ≤ q) (m : Nat) (r : p < L) (d : Bool) :
    (Row a).fits q (sideBill q m) ((Row a).sub (X.atEnd L p d) (after t m)) := by
  rw [atEnd,ite_eq_right (Nat.ne_of_lt r)]
  split
  · rw [view_sub]
    exact view_price _ _ l (w.fronts m p r)
  · exact w.sides m p r d

end Stage

end TLCA12.Offset.Pattern.Parameter.Motion
