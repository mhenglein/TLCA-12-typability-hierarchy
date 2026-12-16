import TLCA12.ParameterPrice

/-! The binary tree bound is sharp for unshared syntax.
A constructor within one symbol of it cannot contain a redex. -/
namespace TLCA12.Offset.Pattern.Parameter.Raw
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

variable {A B : Ty K} {n : Nat} {f : Nat → Ty K}

theorem leaves_pos (a : Con V i) : 1 ≤ leaves a := by
  induction a <;> simp only [leaves] <;> omega

theorem kind_pos (i : Kind) : 1 ≤ Cost.kinds i := by cases i <;> simp only [Cost.kinds] <;> omega

theorem binary (a : Con V i) : 2 * leaves a ≤ size a + 1 := by
  induction a <;> simp only [leaves,size] <;> omega

theorem tight {a : Con V i} (h : size a ≤ 2 * leaves a) : Safe 0 a ∧ ¬Head a := by
  induction a with
  | var => exact ⟨trivial,id⟩
  | @lam W i j a _ =>
    have := kind_pos i
    have := binary a
    simp only [leaves,size] at h
    omega
  | all i a _ =>
    have := kind_pos i
    have := leaves_cost a
    have := leaves_pos a
    simp only [leaves,size] at h
    omega
  | arr a b u v =>
    have := binary a
    have := binary b
    simp only [leaves,size] at h
    exact ⟨⟨(u (by omega)).1,(v (by omega)).1⟩,id⟩
  | ap a b u v =>
    have := binary a
    have := binary b
    simp only [leaves,size] at h
    obtain ⟨w,p⟩ := u (by omega)
    exact ⟨⟨w,(v (by omega)).1,fun z => (p z).elim⟩,id⟩

theorem right_extra (n : Nat) (f : Nat → Ty K) :
    leaves ((rhs n).read f) = leaves ((lhs n).read f) + leaves (f 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lhs,rhs,Form.read,leaves,ih]
    omega

theorem right_fit (n : Nat) (f : Nat → Ty K) (h : ((rhs n).read f).Fits 2) :
    ((lhs n).read f).Fits 2 := by
  induction n with
  | zero => exact h.1
  | succ n ih => exact ⟨ih h.2,h.1⟩

theorem left_cost (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (b : B.Conv ((lhs n).read f)) (ok : B.Fits 2) : 2 * 2^n ≤ size B + 1 :=
  Nat.le_trans (Nat.mul_le_mul_left _ (fixed_price v b ok)) (binary B)

theorem right_cost (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (b : B.Conv ((rhs n).read f)) (ok : B.Fits 2) : 2 * 2^n + 1 ≤ size B := by
  have l := moved_price v b ok
  by_cases h : size B ≤ 2 * leaves B
  · let g := fun i => nf (f i)
    have a : B = (rhs n).read g := by
      rw [← nf_of_safe (tight h).1,nf_eq b,← Compact.normal_read]
    have p : ((lhs n).read g).Conv ((lhs n).read f) := by
      unfold g
      rw [Compact.normal_read]
      exact (conv_nf _).symm
    rw [a] at ok
    have z := fixed_price v p (right_fit n g ok)
    have e := binary ((rhs n).read g)
    rw [right_extra,← a] at e
    have := leaves_pos (g 0)
    omega
  · omega

end TLCA12.Offset.Pattern.Parameter.Raw
