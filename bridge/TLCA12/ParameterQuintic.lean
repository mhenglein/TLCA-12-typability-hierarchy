import TLCA12.ParameterChargeBoth

/-! Monotone estimates for a clock with at most twice the depth in low
phases. We use a round power of two as the final common multiplier. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

def price (n : Nat) := 8192*(n+1)^5

theorem width (v : h ≤ n) (l : L ≤ 2*n) :
    L + h*(L*(3*h+4)) ≤ 6*(n+1)^3 := by
  apply Nat.le_trans
    (Nat.add_le_add l (Nat.mul_le_mul v (Nat.mul_le_mul l
      (show 3*h+4 ≤ 3*n+4 by omega))))
  have e : 6*(n+1)^3 = 2*n + n*(2*n*(3*n+4)) + (10*n^2+16*n+6) := by grind
  rw [e]
  exact Nat.le_add_right _ _

theorem costs (v : q+1 ≤ n) : imageCost q ≤ 20*(n+1)^2 := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left 20
    (Nat.pow_le_pow_left (Nat.succ_le_succ v) 2))
  have e : 20*(q+1+1)^2 = imageCost q + (2*q+56) := by
    unfold imageCost layer reading bound
    grind
  rw [e]
  exact Nat.le_add_right _ _

theorem fill_price (v : q+1 ≤ n) (l : L ≤ 2*n) :
    L * Stage.pathCost q ≤ 56*(n+1)^2 := by
  have u : Stage.pathCost q ≤ 28*(n+1) := by unfold Stage.pathCost reading;omega
  apply Nat.le_trans (Nat.mul_le_mul (show L ≤ 2*(n+1) by omega) u)
  exact Nat.le_of_eq (by grind)

theorem total (n : Nat) :
    amount n (6*(n+1)^3) (6*(n+1)) (20*(n+1)^2) (56*(n+1)^2) ≤ price n := by
  have e : amount n (6*(n+1)^3) (6*(n+1)) (20*(n+1)^2) (56*(n+1)^2) =
      4720*(n+1)^5+1228*(n+1)^4+56*(n+1)^3+4*(n+1)+1 := by
    unfold amount
    grind
  have u := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 4 ≤ 5)
  have v := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 3 ≤ 5)
  have l := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 1 ≤ 5)
  rw [Nat.pow_one] at l
  rw [e,price]
  omega

theorem realize (r : h+1 < 2^m) (w : 2^m ≤ 2*n)
    (e : h+1+m = n) (p : 0 < m) : Budget n 2 (price n) := by
  have v : h+1+1 ≤ n := by omega
  obtain ⟨K,s,t,f,l,_,d,o,a,_⟩ := construction r
  rw [e] at a
  have pos : 0 < imageCost (h+1) := by have := imageCost_ends (h+1);omega
  exact ⟨K,(charged d pos (Nat.le_trans l (width (by omega) w)) (by omega)
    (costs v) (fun i => (o i).raise (fill_price v w)) a).raise (total n)⟩

end TLCA12.Offset.Pattern.Parameter.Motion
