import TLCA12.ParameterPolicy

/-! Under a pooled allowance the required number of uses is the
sum of the componentwise requirements. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

def sum (n : Nat) (u : Nat → Nat) := ((List.range (n+1)).map u).sum

def pooled (n m : Nat) : Policy := fun u => sum n u ≤ m

theorem sum_next (n : Nat) (u : Nat → Nat) : sum (n+1) u = sum n u + u (n+1) := by
  unfold sum
  rw [@List.range_succ (n+1),List.map_append,List.sum_append]
  rfl

theorem pooled_down (n m : Nat) : Down n (pooled n m) := by
  intro x y l v
  apply Nat.le_trans _ v
  clear v
  induction n with
  | zero => exact l 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [sum_next,sum_next]
    exact Nat.add_le_add (ih (fun i j => l i (by omega))) (l _ (Nat.le_refl _))

theorem sum_lower (n : Nat) (hb : 0 < b) :
    n^2 ≤ n + 2 * (sum n (need b) + n) * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := enough hb (n+1)
    rw [sum_next]
    have x : (n+1)^2 = n^2+2*n+1 := by grind
    have z : 2 * (sum n (need b) + need b (n+1) + (n+1)) * b =
        2 * (sum n (need b) + n)*b + 2 * ((need b (n+1)+1)*b) := by grind
    rw [x,z]
    omega

theorem sum_upper (n b : Nat) : sum n (need b) * b ≤ n^2 := by
  induction n with
  | zero => simp [sum,need]
  | succ n ih =>
    rw [sum_next,Nat.add_mul]
    have v : need b (n+1)*b ≤ n := by
      rw [need,Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_div_le _ _) (by omega)
    have x : (n+1)^2 = n^2+2*n+1 := by grind
    omega

theorem sum_zero (_hb : 0 < b) (l : n ≤ b) : sum n (need b) = 0 := by
  induction n with
  | zero => simp [sum,need]
  | succ n ih =>
    rw [sum_next,ih (by omega),Nat.zero_add,need]
    exact Nat.div_eq_of_lt (by omega)

end TLCA12.Offset.Pattern.Parameter.Reuse
