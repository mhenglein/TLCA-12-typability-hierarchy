import TLCA12.ParameterSharp

/-! A binary increment without a table. The least significant
digit comes first. A carry out of the last digit duplicates the
original cell under an arrow. -/
namespace TLCA12.Offset.Pattern.Parameter.Compact
open FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W : List Kind} {i j : Kind} {n : Nat}

abbrev Reg := bank .star

def part (f : Con V (Reg (n+1))) (b : Bool) : Con V (Reg n) :=
  f.ap (bit V b)

theorem part_sub (f : Con V (Reg (n+1))) (b : Bool) (s : KSub V W) :
    (part f b).sub s = part (f.sub s) b := by
  cases b <;> rfl

theorem part_ok {f : Con V (Reg (n+1))} {r : Nat} (h : f.Fits r)
    (hr : 2 ≤ r) (b : Bool) : (part f b).Fits r :=
  ⟨h,(bit_ok b).mono hr⟩

def select (f g : Con V (Reg n)) : Con V (Reg (n+1)) :=
  .lam (pointwise _ (.var .top) (f.ren KRen.wk) (g.ren KRen.wk))

theorem select_part (f g : Con V (Reg n)) (b : Bool) :
    Test (Reg n) (part (select f g) b) (if b then g else f) := by
  refine chain (fromConv (.beta _ _)) ?_
  unfold Con.openAt
  rw [pairSub]
  simp only [Con.sub,KSub.first,cancel]
  cases b
  · exact (laws f g).1
  · exact (laws f g).2

def carry : (n : Nat) → Con V (Reg n) → Con V (Reg n)
  | 0, f => .arr f f
  | n+1, f => select (part f true) (carry n (part f false))

theorem carry_ok {f : Con V (Reg n)} (h : f.Fits 2) : (carry n f).Fits 2 := by
  induction n with
  | zero => exact ⟨h,h⟩
  | succ n ih =>
    exact ⟨bank_low (n+1) (Nat.zero_le _),point_ok (show Flag.order ≤ 2 by decide)
      ((part_ok h (Nat.le_refl _) true).ren _)
      ((ih (part_ok h (Nat.le_refl _) false)).ren _)⟩

theorem carry_part (f : Con V (Reg (n+1))) (b : Bool) :
    Test (Reg n) (part (carry (n+1) f) b)
      (if b then carry n (part f false) else part f true) :=
  select_part _ _ _

end TLCA12.Offset.Pattern.Parameter.Compact
