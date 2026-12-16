import TLCA12.ParameterThreshold

/-! One further application per filling eventually saves more than
any fixed polynomial factor, even though the constructor order stays three. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

theorem square (k : Nat) (l : 4 ≤ k) : k^2 ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases w : 4 ≤ k
    · have x := ih w
      have u := Nat.mul_le_mul_right k w
      rw [Nat.pow_succ 2 k]
      rw [← Nat.pow_two] at u
      have r : (k+1)^2 = k^2+2*k+1 := by grind
      omega
    · obtain rfl : k = 3 := by omega
      decide

theorem dominate (c : Nat) (l : 2^(2*c+4) ≤ n+1) : c*((n+1).log2+1) ≤ n := by
  let d := (n+1).log2
  have u : 2*c+4 ≤ d := (Nat.le_log2 (Nat.succ_ne_zero n)).mpr l
  have e : d^2 ≤ n+1 := Nat.le_trans (square d (by omega))
    (Nat.log2_self_le (Nat.succ_ne_zero n))
  have x : (2*c+4)*d ≤ d*d := Nat.mul_le_mul_right d u
  have y := Nat.le_mul_of_pos_right c (by omega : 0 < d)
  rw [Nat.add_mul,Nat.mul_assoc,← Nat.pow_two] at x
  change c*(d+1) ≤ n
  rw [Nat.mul_succ]
  omega

def barrier (h p : Nat) := (h+2)*((h+1)*(p+12)+2)

theorem margin (u : barrier h p *((n+1).log2+1) ≤ n) :
    (h+1)*(((n+1).log2+1)*(p+11) + (n/(h+2)+1)) + 1 < n := by
  let d := (n+1).log2+1
  let a := (h+1)*(d*(p+11)+1)+2
  have w : (h+2)*a ≤ n := by
    apply Nat.le_trans _ u
    unfold barrier
    rw [Nat.mul_assoc (h+2)]
    apply Nat.mul_le_mul_left
    change _ ≤ ((h+1)*(p+12)+2)*d
    rw [Nat.add_mul,Nat.mul_assoc (h+1)]
    have l : d*(p+11)+1 ≤ (p+12)*d := by
      rw [Nat.mul_comm d,show p+12 = p+11+1 from rfl,Nat.succ_mul (p+11) d]
      unfold d;omega
    exact Nat.add_le_add (Nat.mul_le_mul_left _ l) (by unfold d;omega)
  have y : a ≤ n/(h+2) := (Nat.le_div_iff_mul_le (by omega : 0 < h+2)).mpr
    (by rw [Nat.mul_comm];exact w)
  have z := Nat.mul_div_le n (h+2)
  rw [show h+2 = h+1+1 from rfl,Nat.succ_mul] at z
  change (h+1)*(n/(h+2)) + n/(h+2) ≤ n at z
  change (h+1)*(d*(p+11)+(n/(h+2)+1))+1 < n
  rw [Nat.add_comm (n/(h+2)),← Nat.add_assoc,Nat.mul_add (h+1)]
  unfold a at y
  omega

theorem strict (h p : Nat) :
    ∃ N, ∀ n ≥ N, ∃ m, Cap n (h+1) m ∧ ¬ Cap n h ((n+1)^p*m) := by
  refine ⟨2^(2*barrier h p+4),?_⟩
  intro n l
  have hn : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) l
  let b := n/(h+2)+1
  have u : n ≤ (h+1+1)*b := Nat.le_of_lt (Nat.lt_mul_div_succ n (by omega))
  refine ⟨_,upper u,?_⟩
  intro smaller
  have z := Nat.mul_le_mul_left ((n+1)^p) (budget_le hn b)
  rw [← Nat.mul_assoc,← Nat.pow_add] at z
  have x := Nat.mul_le_mul_right (2^b) (Nat.pow_le_pow_left (log_upper n) (p+11))
  rw [← Nat.pow_mul,← Nat.pow_add] at x
  have c := log_cost hn smaller (Nat.le_trans z x)
  exact Nat.not_le_of_lt (margin (dominate (barrier h p) (by omega))) c

end TLCA12.Offset.Pattern.Parameter.Reuse
