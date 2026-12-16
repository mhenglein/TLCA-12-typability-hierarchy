import TLCA12.ParameterBlockCost

/-! A uniform polynomial in n exists precisely when the permitted
number of applications per filling scales at least as n / log n. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

def Poly (g : Nat → Nat) := ∃ p : Nat, ∀ n : Nat, 0 < n → Cap n (g n) ((n+1)^p)

def Enough (g : Nat → Nat) :=
  ∃ q : Nat, ∀ n : Nat, 0 < n → n ≤ (g n+1)*(q*(n+1).log2)

theorem log_upper (n : Nat) : n+1 ≤ 2^((n+1).log2+1) :=
  Nat.le_of_lt ((Nat.log2_eq_iff (Nat.succ_ne_zero n)).mp rfl).2

theorem log_lower (hn : 0 < n) : 1 ≤ (n+1).log2 :=
  (Nat.le_log2 (Nat.succ_ne_zero n)).mpr (by omega)

theorem exponents (u : 2^p ≤ 2^q) : p ≤ q :=
  Nat.le_of_not_lt (fun w => Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide) w) u)

theorem log_cost (hn : 0 < n) (v : Cap n h m) (l : m ≤ 2^p) :
    n ≤ (h+1)*p + 1 := by
  have a := Nat.le_trans (lower hn v) (Nat.pow_le_pow_left l (h+1))
  rw [← Nat.pow_mul,Nat.mul_comm p] at a
  have := exponents a
  omega

theorem necessary (hn : 0 < n) (v : Cap n h ((n+1)^p)) :
    n ≤ (h+1)*((2*p+1)*(n+1).log2) := by
  have a := Nat.pow_le_pow_left (log_upper n) p
  rw [← Nat.pow_mul] at a
  have u := log_cost hn v a
  have z := log_lower hn
  have l : ((n+1).log2+1)*p + 1 ≤ (2*p+1)*(n+1).log2 := by
    have w := Nat.mul_le_mul_right p (by omega : (n+1).log2+1 ≤ 2*(n+1).log2)
    rw [Nat.add_mul (2*p),Nat.one_mul,Nat.mul_right_comm 2 p]
    omega
  apply Nat.le_trans u
  apply Nat.le_trans _ (Nat.mul_le_mul_left (h+1) l)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem budget_le (hn : 0 < n) (b : Nat) :
    budget n b ≤ (n+1)^11 * 2^b := by
  have y : 2^9 ≤ (n+1)^9 := Nat.pow_le_pow_left (by omega) _
  rw [budget,show 11 = 9+2 from rfl,Nat.pow_add (n+1)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ y)

theorem sufficient (hn : 0 < n) (l : n ≤ (h+1)*(q*(n+1).log2)) :
    Cap n h ((n+1)^(11+q)) := by
  apply (upper l).raise (Nat.le_refl _)
  apply Nat.le_trans (budget_le hn _)
  rw [Nat.pow_add,Nat.pow_mul']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.log2_self_le (Nat.succ_ne_zero n)) _)

theorem polynomial (g : Nat → Nat) : Poly g ↔ Enough g := by
  constructor
  · rintro ⟨p,u⟩
    exact ⟨2*p+1,fun n hn => necessary hn (u n hn)⟩
  · rintro ⟨q,u⟩
    exact ⟨11+q,fun n hn => sufficient hn (u n hn)⟩

end TLCA12.Offset.Pattern.Parameter.Reuse
