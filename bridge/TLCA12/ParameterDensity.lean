import TLCA12.ParameterDistribution

/-! A quadratic size bound forces quadratically many written uses.
This already holds for the filling list, regardless of proof length. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

theorem allocation (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (ok : ∀ i, (f i).Fits 3) (k : Nat) (e : fillSize n f ≤ 2^k * n^2) :
    n^2 ≤ (4*(k+1)+3)*n + 4*(k+1)*count n f := by
  have w := distribution v ok (k+1)
  rw [Nat.pow_succ'] at w
  have a := Nat.le_mul_of_pos_left n (Nat.pow_pos (by decide : 0 < 2) (n := k))
  have u : 2 * ((k+1) * (2 * 2^k)) * (count n f+n) =
      2^k * (4*(k+1)*(count n f+n)) := by grind
  rw [u,Nat.mul_assoc 2 (2^k),Nat.mul_assoc 2 (2^k)] at w
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := k))
  have y : (4*(k+1)+3)*n + 4*(k+1)*count n f =
      4*(k+1)*(count n f+n) + 3*n := by grind
  rw [y,Nat.mul_add (2^k),← Nat.mul_assoc (2^k) 3,Nat.mul_comm (2^k) 3,Nat.mul_assoc 3 (2^k) n]
  omega

theorem density (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (ok : ∀ i, (f i).Fits 3) (k : Nat) (e : fillSize n f ≤ 2^k * n^2)
    (l : 8*(k+1)+6 ≤ n) : n^2 ≤ 8*(k+1)*count n f := by
  have w := allocation v ok k e
  have b : 2*((4*(k+1)+3)*n) ≤ n^2 := by
    rw [← Nat.mul_assoc,Nat.pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have c : 8*(k+1)*count n f = 2*(4*(k+1)*count n f) := by grind
  omega

end TLCA12.Offset.Pattern.Parameter.Reuse
