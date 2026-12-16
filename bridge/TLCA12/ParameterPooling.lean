import TLCA12.ParameterStep

/-! Pooling hn uses gives the same exponential rate as permitting
2h uses at every slot. The estimates here concern integer budgets. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

theorem slope_lower (hn : 0 < n) (hb : 0 < b) (l : sum n (need b) ≤ h*n) :
    n ≤ (2*h+1)*b + 2 := by
  have a := affine n (2*h+1) hb
  have w : (2*h+2)*n + 2*(h*n) = 2*(2*h+1)*(n-1) + 2*(2*h+1) := by
    rw [← Nat.mul_succ (2*(2*h+1)) (n-1),show (n-1).succ = n by omega]
    grind
  have z : (2*h+2)*((2*h+1)*b+2) =
      (2*h+1)*(2*h+1+1)*b + 2*(2*h+1) + 2 := by grind
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*h+2)
  rw [z]
  omega

theorem slope_gap (h r : Nat) :
    2*r*(2*h+1) ≤ (h+r)*(h+r+1) := by
  by_cases u : r ≤ h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le u
    grind
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (by omega : h+1 ≤ r)
    grind

theorem slope_upper (hb : 0 < b) (l : n ≤ (2*h+1)*b) :
    sum n (need b) ≤ h*n := by
  apply (frontier hb).mpr
  intro k _
  apply Nat.le_trans (Nat.mul_le_mul_left _ (by omega : n-1 ≤ n))
  by_cases v : k ≤ h
  · rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right n v)) (Nat.le_add_right _ _)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : h ≤ k)
  have u := Nat.mul_le_mul_left (2*r) l
  rw [← Nat.mul_assoc] at u
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc 2 h]
  exact Nat.add_le_add_left (Nat.le_trans u (Nat.mul_le_mul_right b (slope_gap h r))) _

theorem pooling (hn : 0 < n) (hb : 0 < b) (h : Nat) :
    (Feasible n (pooled n (h*n)) (2^b) → n ≤ (2*h+1)*b+2) ∧
    (n ≤ (2*h+1)*b → Feasible n (pooled n (h*n)) (budget n b)) := by
  constructor
  · intro w
    exact slope_lower hn hb (required hn hb (pooled_down n (h*n)) w)
  · intro l
    exact attainable hb (pooled_down n (h*n)) (slope_upper hb l)

end TLCA12.Offset.Pattern.Parameter.Reuse
