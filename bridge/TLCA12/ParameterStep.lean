import TLCA12.ParameterPooledCost

/-! A recurrence and an affine description of the required sum.
Every integer index gives a lower bound, and one of them is exact. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

theorem step (n : Nat) (hb : 0 < b) :
    sum (n+b) (need b) = sum n (need b) + (n-1) := by
  induction n with
  | zero =>
    rw [Nat.zero_add,sum_zero hb (Nat.le_refl _)]
    simp [sum,need]
  | succ n ih =>
    rw [Nat.succ_add,sum_next,ih,sum_next]
    cases n with
    | zero =>
      have z : need b (0+b+1) = 0 := by
        unfold need
        exact Nat.div_eq_of_lt (by omega)
      rw [z]
      simp [need]
    | succ n =>
      have z : need b (n+1+b+1) = need b (n+1+1)+1 := by
        unfold need
        rw [show n+1+b+1-2 = (n+1+1-2)+b by omega,Nat.add_div_right _ hb]
      rw [z]
      omega

theorem affine (n k : Nat) (hb : 0 < b) :
    2*k*(n-1) ≤ 2*sum n (need b) + k*(k+1)*b := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    by_cases r : n ≤ b
    · apply Nat.le_trans (Nat.mul_le_mul_left (2*(k+1)) (by omega : n-1 ≤ b))
      apply Nat.le_trans _ (Nat.le_add_left _ _)
      exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm 2];exact Nat.mul_le_mul_left _ (by omega))
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ n)
      rw [Nat.add_comm] at hu
      subst n
      rw [step _ hb,show u+b-1 = u-1+b by omega]
      have := ih u
      grind

theorem peak (n : Nat) (hb : 0 < b) :
    ∃ k ≤ n, 2*k*(n-1) = 2*sum n (need b) + k*(k+1)*b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases r : n ≤ b
    · exact ⟨0,Nat.zero_le _,by simp [sum_zero hb r]⟩
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ n)
    rw [Nat.add_comm] at hu
    subst n
    obtain ⟨k,l,e⟩ := ih u (by omega)
    refine ⟨k+1,by omega,?_⟩
    rw [step _ hb,show u+b-1 = u-1+b by omega]
    grind

theorem frontier (hb : 0 < b) :
    sum n (need b) ≤ m ↔ ∀ k ≤ n, 2*k*(n-1) ≤ 2*m + k*(k+1)*b := by
  constructor
  · intro l k _
    exact Nat.le_trans (affine n k hb) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) _)
  · intro l
    obtain ⟨k,u,e⟩ := peak n hb
    have := l k u
    omega

end TLCA12.Offset.Pattern.Parameter.Reuse
