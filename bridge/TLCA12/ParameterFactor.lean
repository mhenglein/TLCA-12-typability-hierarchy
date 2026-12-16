import TLCA12.ParameterGrowth

/-! Each application taking an order-two argument can add at most
one factor to a product whose factors share the available leaves. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

def uses : {V : List Kind} → {i : Kind} → Con V i → Nat
  | _, _, .var _ => 0
  | _, _, .all _ a => uses a
  | _, _, .arr a b => uses a + uses b
  | _, _, .lam a => uses a
  | _, _, @Con.ap _ j _ g a =>
    if j.order ≤ 1 then uses g + uses a else uses g + uses a + 1

def Split (w n h : Nat) :=
  ∃ (x : Nat) (xs : List Nat), 1 ≤ x ∧ 1 ≤ xs.prod ∧
    w ≤ x*xs.prod ∧ x+xs.sum = n ∧ xs.length ≤ h

variable {v w l r : Nat}

theorem Split.add (a : Split v n l) (b : Split w m r) : Split (v+w) (n+m) (l+r) := by
  obtain ⟨x,xs,hx,px,ux,rfl,lx⟩ := a
  obtain ⟨y,ys,hy,py,uy,rfl,ly⟩ := b
  refine ⟨x+y,xs++ys,by omega,?_,?_,?_,?_⟩
  · rw [List.prod_append_nat]
    exact Nat.mul_pos px py
  · rw [List.prod_append_nat,Nat.add_mul]
    have s : xs.prod ≤ xs.prod*ys.prod := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left xs.prod py
    have t : ys.prod ≤ xs.prod*ys.prod := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right ys.prod px
    exact Nat.add_le_add (Nat.le_trans ux (Nat.mul_le_mul_left x s))
      (Nat.le_trans uy (Nat.mul_le_mul_left y t))
  · rw [List.sum_append];omega
  · rw [List.length_append];omega

theorem Split.mul (a : Split v n l) (b : Split w m r) : Split (v*w) (n+m) (l+r+1) := by
  obtain ⟨x,xs,hx,px,ux,rfl,lx⟩ := a
  obtain ⟨y,ys,hy,py,uy,rfl,ly⟩ := b
  refine ⟨x,xs++(y::ys),hx,?_,?_,?_,?_⟩
  · rw [List.prod_append_nat,List.prod_cons]
    exact Nat.mul_pos px (Nat.mul_pos hy py)
  · rw [List.prod_append_nat,List.prod_cons,← Nat.mul_assoc]
    exact Nat.mul_le_mul ux uy
  · rw [List.sum_append,List.sum_cons];omega
  · rw [List.length_append,List.length_cons];omega

theorem factor (a : Con V i) : Split (Third.weight a) (leaves a) (uses a) := by
  induction a with
  | var | all => exact ⟨1,[],Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,rfl,Nat.zero_le _⟩
  | lam _ ih => exact ih
  | arr _ _ u v => exact u.add v
  | ap _ _ u v =>
    rw [Third.weight,Raw.leaves,uses]
    split
    · exact u.add v
    · exact u.mul v

end TLCA12.Offset.Pattern.Parameter.Reuse
