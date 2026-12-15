import TLCA12.ParameterFactor

/-! Two estimates from the same partition. The first gives the
exponential rate at a fixed cap. The second handles uneven allocations. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

theorem prod_le (xs : List Nat) (h : xs.sum ≤ m) : xs.prod ≤ m^xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.prod_cons,List.length_cons,Nat.pow_succ']
    rw [List.sum_cons] at h
    exact Nat.mul_le_mul (by omega) (ih (by omega))

theorem part_price (b n : Nat) (hb : 0 < b) : n^b ≤ b^b * 2^n := by
  have l : n ≤ b * 2^(n/b) :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ n hb))
      (Nat.mul_le_mul_left b Nat.lt_two_pow_self)
  apply Nat.le_trans (Nat.pow_le_pow_left l b)
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm (n/b)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le n b))

theorem scaled (xs : List Nat) (hb : 0 < b) :
    xs.prod ^ b ≤ (b^b)^xs.length * 2^xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.prod_cons,List.length_cons,List.sum_cons,Nat.mul_pow,
      Nat.pow_succ',Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (part_price b a hb) ih

theorem price (a : Con V i) (u : uses a ≤ h) (l : leaves a ≤ m) :
    Third.weight a ≤ m^(h+1) := by
  obtain ⟨x,xs,hx,_,w,e,p⟩ := factor a
  have c : (x::xs).sum ≤ m := by rw [List.sum_cons,e];exact l
  apply Nat.le_trans (Nat.le_trans w (prod_le _ c))
  rw [List.length_cons]
  exact Nat.pow_le_pow_right (by omega) (by omega)

theorem tax (a : Con V i) (hb : 0 < b) :
    Third.weight a ^ b ≤ (b^b)^(uses a+1) * 2^leaves a := by
  obtain ⟨x,xs,_,_,w,e,p⟩ := factor a
  apply Nat.le_trans (Nat.le_trans (Nat.pow_le_pow_left w b) (scaled (x::xs) hb))
  rw [List.length_cons,List.sum_cons,e]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos hb) (by omega))

end TLCA12.Offset.Pattern.Parameter.Reuse
