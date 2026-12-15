import TLCA12.ParameterDistribution

/-! A literal binary tree. The only new applications supply
first-order selectors. They do not count against the cap. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

def spread : (n : Nat) → Con V (Reg n) → Ty V
  | 0, a => a
  | n+1, a => .arr (spread n (part a false)) (spread n (part a true))

theorem uses_ren (a : Con V i) (r : KRen V W) : uses (a.ren r) = uses a := by
  induction a generalizing W <;> simp only [Con.ren,uses, *]

theorem uses_part (a : Con V (Reg (n+1))) (b : Bool) : uses (part a b) = uses a := by
  cases b <;> rfl

theorem spread_sub (a : Con V (Reg n)) (r : KSub V W) :
    (spread n a).sub r = spread n (a.sub r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spread,Con.sub,ih,ih,part_sub,part_sub,spread]

theorem spread_size (a : Con V (Reg n)) :
    size (spread n a) + 1 = (size a + 6*n + 1) * 2^n := by
  induction n with
  | zero => rw [Nat.pow_zero,Nat.mul_one];rfl
  | succ n ih =>
    have x := ih (part a false)
    have y := ih (part a true)
    rw [part_size] at x y
    rw [spread,size,Nat.pow_succ]
    grind

theorem spread_ok {a : Con V (Reg n)} (e : a.Fits 3) : (spread n a).Fits 3 := by
  induction n with
  | zero => exact e
  | succ n ih =>
    exact ⟨ih (part_ok e (by decide) false),ih (part_ok e (by decide) true)⟩

theorem spread_zero {a : Con V (Reg n)} (e : uses a = 0) : uses (spread n a) = 0 := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [spread,uses,ih (by rw [uses_part,e]),ih (by rw [uses_part,e])]

theorem spread_conv {a c : Con V (Reg n)} (e : a.Conv c) :
    (spread n a).Conv (spread n c) := by
  induction n with
  | zero => exact e
  | succ n ih =>
    exact .arr (ih (e.ap (.refl _))) (ih (e.ap (.refl _)))

theorem spread_tree (a : Con V (Reg n)) : (spread n a).Conv (tree n a) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    exact (Con.Conv.arr (ih (part a false)) (ih (part a true))).trans (tree_split a).symm

end TLCA12.Offset.Pattern.Parameter.Reuse
