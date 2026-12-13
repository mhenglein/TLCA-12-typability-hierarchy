import TLCA12.LongPathChain

/-! A quadratic bound on the raw observation type is impossible at
order r ≤ j. The contradiction uses Peng's normal form and tower
bound at proper kind. -/
namespace TLCA12.Offset.LongPath
open FomegaCollapse Spine

variable {r j q N n : Nat}

theorem growth (d : Done r j q N n) :
    tower (j+1) n + 1 ≤ tower r ((1+(n+1)*span q 1)*N) := by
  obtain ⟨_,C,h,g⟩ := d
  have len := ((Steps.chain_normal j n).ranked g).leading
  have top := value_le_tower (safe_of_fits g.fits)
  have b : span q N = span q 1 * N := by
    simp only [span,Cost.grow,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,← b]
  exact Nat.le_trans len (Nat.le_trans top (tower_mono _ h))

private theorem up (le : r ≤ j) (x : Nat) : tower r x ≤ tower j x := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt Nat.lt_two_pow_self)

theorem impossible (le : r ≤ j) (a b : Nat)
    (all : ∀ n, Done r j q (a+b*n) n) : False := by
  let c := span q 1
  obtain ⟨m,large⟩ := exceed 0 (max (1+c) a) (max (c+c) (b+b))
  rw [tower_zero,tower_succ,tower_zero] at large
  have left : 1+(m+m+1)*c < 2^m := by
    have l := Nat.add_le_add (Nat.le_max_left (1+c) a)
      (Nat.mul_le_mul_right m (Nat.le_max_left (c+c) (b+b)))
    rw [Nat.succ_mul,Nat.mul_comm (m+m),Nat.mul_add]
    rw [Nat.add_mul] at l
    omega
  have right : a+b*(m+m) < 2^m := by
    have l := Nat.add_le_add (Nat.le_max_right (1+c) a)
      (Nat.mul_le_mul_right m (Nat.le_max_right (c+c) (b+b)))
    rw [Nat.mul_add]
    rw [Nat.add_mul] at l
    omega
  have prod : (1+(m+m+1)*c)*(a+b*(m+m)) < 2^(m+m) := by
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt left right
  have e := Nat.le_trans (tower_mono r (Nat.le_of_lt prod)) (up le _)
  rw [tower_push] at e
  exact Nat.not_succ_le_self _ (Nat.le_trans (growth (all (m+m))) e)

end TLCA12.Offset.LongPath
