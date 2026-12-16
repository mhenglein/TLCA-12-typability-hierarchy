import TLCA12.ParameterBind

/-! The syntax has a positive arithmetic weight. Only an application
with second-order operand needs multiplication. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}

variable {X : Sources V K} {q : Calls K j i}

def weight : {V : List Kind} → {i : Kind} → Con V i → Nat
  | _, _, .var _ => 1
  | _, _, .all _ _ => 1
  | _, _, .arr a b => weight a + weight b
  | _, _, .lam a => weight a
  | _, _, @Con.ap _ k _ g a =>
    if k.order ≤ 1 then weight g + weight a else weight g * weight a

theorem positive (a : Con V i) : 1 ≤ weight a := by
  induction a with
  | var | all => exact Nat.le_refl _
  | lam _ ih => exact ih
  | arr _ _ u _ => exact Nat.le_trans u (Nat.le_add_right _ _)
  | ap g a u v =>
    rw [weight]
    split
    · exact Nat.le_trans u (Nat.le_add_right _ _)
    · exact Nat.mul_pos u v

theorem major (a : Con V i) : 2 * weight a ≤ 2 ^ leaves a := by
  induction a with
  | var | all => exact Nat.le_refl _
  | lam _ ih => exact ih
  | arr a b u v =>
    rw [weight,Raw.leaves,Nat.pow_add]
    have z := Nat.mul_le_mul u v
    have m := Nat.mul_le_mul_left (weight a) (positive b)
    have n := Nat.mul_le_mul_right (weight b) (positive a)
    simp only [Nat.mul_one] at m
    simp only [Nat.one_mul] at n
    rw [Nat.mul_mul_mul_comm] at z
    omega
  | ap g a u v =>
    rw [weight,Raw.leaves,Nat.pow_add]
    have z := Nat.mul_le_mul u v
    have m := Nat.mul_le_mul_left (weight g) (positive a)
    have n := Nat.mul_le_mul_right (weight a) (positive g)
    simp only [Nat.mul_one] at m
    simp only [Nat.one_mul] at n
    rw [Nat.mul_mul_mul_comm] at z
    split <;> omega

def CoversCost (s t : KSub K K) (a : Con V i) :=
  ∀ ⦃j : Kind⦄ ⦃M : Nat⦄, 1 ≤ M → ∀ ⦃X : Sources V K⦄, Fits s t M X →
    ∀ (q : Calls K j i), Calls.Valid s t M q → j.order ≤ 1 →
      Funds s t a (M * weight a) X q

theorem CoversCost.supply {a : Con V i} (w : CoversCost s t a) (l : i.order ≤ 2)
    (m : 1 ≤ M) (v : Fits s t M X) : Sound s t (M * weight a) (instances X a) := by
  constructor
  · intro D b h
    obtain ⟨u,p,rfl⟩ := h
    exact v.link p a
  · right
    refine ⟨l,?_⟩
    intro j low q
    obtain ⟨E,z,r⟩ := w m v (Calls.ofArgs s t q) (Calls.ofArgs_valid s t M q l) low
    refine ⟨E,z,?_⟩
    intro D sub b h p y
    obtain ⟨u,e,rfl⟩ := h
    exact r sub e (Calls.ofArgs_match y)

end TLCA12.Offset.Pattern.Parameter.Third
