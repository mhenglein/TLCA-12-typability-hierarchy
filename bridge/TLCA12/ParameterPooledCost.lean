import TLCA12.ParameterPool

/-! A total budget, with no restrictions on how it is distributed. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

def TotalPoly (g : Nat → Nat) :=
  ∃ p : Nat, ∀ n : Nat, 0 < n → Feasible n (pooled n (g n)) ((n+1)^p)

def TotalEnough (g : Nat → Nat) :=
  ∃ c : Nat, ∀ n : Nat, 0 < n → n^2 ≤ c*(g n+n)*(n+1).log2

theorem total_necessary (hn : 0 < n) (v : Feasible n (pooled n m) ((n+1)^p)) :
    n^2 ≤ (4*p+3)*(m+n)*(n+1).log2 := by
  let d := (n+1).log2
  let b := (d+1)*p+1
  have hb : 0 < b := Nat.succ_pos _
  have l : (n+1)^p ≤ 2^b := by
    apply Nat.le_trans (Nat.pow_le_pow_left (log_upper n) p)
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have a : sum n (need b) ≤ m := required hn hb (pooled_down n m) (v.raise l)
  have z : 1 ≤ d := log_lower hn
  have r : b ≤ (2*p+1)*d := by
    have j := Nat.mul_le_mul_right p (by omega : d+1 ≤ 2*d)
    rw [Nat.add_mul (2*p),Nat.one_mul,Nat.mul_right_comm 2 p]
    unfold b;omega
  have u := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right a n)) r
  have y : n ≤ (m+n)*d :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_right _ z)
  apply Nat.le_trans (sum_lower n hb)
  apply Nat.le_trans (Nat.add_le_add y u)
  change _ ≤ (4*p+3)*(m+n)*d
  exact Nat.le_of_eq (by grind)

theorem choose (hn : 0 < n) (l : n^2 ≤ q*(m+n)*(n+1).log2) :
    sum n (need (2*q*(n+1).log2+1)) ≤ m := by
  let d := (n+1).log2
  let b := 2*q*d+1
  have hb : 0 < b := Nat.succ_pos _
  change sum n (need b) ≤ m
  by_cases w : n ≤ m
  · apply Nat.le_of_mul_le_mul_right _ hb
    apply Nat.le_trans (sum_upper _ _) (Nat.le_trans l _)
    have z := Nat.mul_le_mul_right d (Nat.mul_le_mul_left q
      (by omega : m+n ≤ 2*m))
    apply Nat.le_trans z
    unfold b
    grind
  · have a : n ≤ b := by
      apply Nat.le_of_mul_le_mul_left _ hn
      rw [← Nat.pow_two]
      have z := Nat.mul_le_mul_right d (Nat.mul_le_mul_left q
        (by omega : m+n ≤ 2*n))
      apply Nat.le_trans (Nat.le_trans l z)
      unfold b
      grind
    rw [sum_zero hb a];omega

theorem total_sufficient (hn : 0 < n) (l : n^2 ≤ q*(m+n)*(n+1).log2) :
    Feasible n (pooled n m) ((n+1)^(11+(2*q+1))) := by
  have y := attainable (b := 2*q*(n+1).log2+1) (Nat.succ_pos _) (pooled_down n m) (choose hn l)
  apply y.raise
  apply Nat.le_trans (budget_le hn _)
  rw [Nat.pow_add (n+1) 11,Nat.pow_add 2,Nat.pow_mul' 2]
  apply Nat.mul_le_mul_left
  rw [Nat.pow_succ (n+1)]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.log2_self_le (Nat.succ_ne_zero n)) _)
    (by omega)

theorem pooled_polynomial (g : Nat → Nat) : TotalPoly g ↔ TotalEnough g := by
  constructor
  · rintro ⟨p,u⟩
    exact ⟨4*p+3,fun n hn => total_necessary hn (u n hn)⟩
  · rintro ⟨q,u⟩
    exact ⟨11+(2*q+1),fun n hn => total_sufficient hn (u n hn)⟩

end TLCA12.Offset.Pattern.Parameter.Reuse
