import TLCA12.ParameterCode
import TLCA12.CostWritten

/-! Costs in the existing tree measure. Binder kind annotations are
written out and every variable occurrence costs one. No sharing in size. -/
namespace TLCA12.Offset.Pattern.Parameter.Compact
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector
variable {V W : List Kind} {i j : Kind} {n : Nat}

theorem header_size (n : Nat) : kinds (Reg n) = 6*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 5 + kinds (Reg n) + 1 = _
    omega

theorem size_ren (f : Con V i) (r : KRen V W) : size (f.ren r) = size f := by
  induction f generalizing W <;> simp only [Con.ren,size, *]

theorem part_size (f : Con V (Reg (n+1))) (b : Bool) :
    size (part f b) = size f + 6 := by
  cases b <;> rfl

theorem tree_size (f : Con V (Reg n)) : size (tree n f) = size f + 32*n := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    have h : size (branchAt f) = size f + 2 :=
      congrArg (· + 2) (size_ren f (KRen.wk (j := Flag)))
    change 23 + (5 + size (tree n (branchAt f)) + 1) + 1 = _
    rw [ih,h]
    omega

theorem point_size (q : Con V Flag) (a b : Con V (Reg n)) :
    size (pointwise _ q a b) = size q + size a + size b + 10*n + 2 := by
  induction n generalizing V with
  | zero =>
    change size q + size a + 1 + size b + 1 = _
    omega
  | succ n ih =>
    change 5 + size (pointwise (Reg n) (q.ren (KRen.wk (j := Flag)))
      (branchAt a) (branchAt b)) + 1 = _
    rw [ih,size_ren]
    have u (f : Con V (Reg (n+1))) : size (branchAt f) = size f + 2 :=
      congrArg (· + 2) (size_ren f (KRen.wk (j := Flag)))
    rw [u,u]
    omega

theorem select_size (f g : Con V (Reg n)) :
    size (select f g) = size f + size g + 10*n + 9 := by
  change 5 + size (pointwise (Reg n) (.var (.top (V := V) (k := Flag)))
    (f.ren KRen.wk) (g.ren KRen.wk)) + 1 = _
  rw [point_size,size_ren,size_ren,size]
  omega

theorem carry_size (f : Con V (Reg n)) :
    size (carry n f) = (n+2)*size f + 8*n*n + 19*n + 1 := by
  induction n with
  | zero =>
    change size f + size f + 1 = _
    rw [Nat.mul_comm 2]
    omega
  | succ n ih =>
    rw [carry,select_size,ih,part_size,part_size]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem fill_size (f : Con V (Reg n)) (i : Nat) :
    size (fill n f i) ≤ size f + 32*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [fill]
    split
    · rw [tree_size,part_size]; omega
    · have h := ih (part f false)
      rw [part_size] at h
      omega

theorem tick_size (n : Nat) :
    size (carry n (reg n)) = 8*n*n + 20*n + 3 := by
  rw [carry_size,reg,size,Nat.mul_one]
  omega

end TLCA12.Offset.Pattern.Parameter.Compact
