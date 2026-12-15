import TLCA12.ParameterCountUp

/-! Linear written length of the increment, including annotations. -/
namespace TLCA12.Offset.Pattern.Parameter.Linear
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector Compact Arity
variable {V W : List Kind} {i j : Kind} {n r : Nat}

theorem sum_size (c b : Con V Flag) : size (sumBit c b) = size c + 2 * size b + 14 := by
  simp only [sumBit,wk2,lam2,app2,fst,size,size_ren,Cost.kinds]
  omega

theorem next_size (c b : Con V Flag) : size (nextBit c b) = size c + size b + 11 := by
  simp only [nextBit,wk2,lam2,app2,fst,size,size_ren,Cost.kinds]
  omega

theorem digit_size (f : Con V (Reg (n+1))) (c b : Con V Flag) :
    size (digit f c b) = size f + size c + 2 * size b + 15 := by
  change size f + size (sumBit c b) + 1 = _
  rw [sum_size]
  omega

theorem advance_size (f : Con V (Reg n)) (c : Con V Flag) :
    size (advance n f c) ≤ 3 * size f + 4 * size c + 80*n := by
  induction n generalizing V with
  | zero =>
    change size c + size f + 1 + (size f + size f + 1) + 1 ≤ _
    have := Raw.leaves_pos c
    have := Raw.leaves_cost c
    omega
  | succ n ih =>
    let x : Con (Flag :: V) Flag := .var .top
    let y : Con (Flag :: Flag :: V) Flag := .var .top
    let g := digit (f.ren KRen.wk) (c.ren KRen.wk) x
    change 5 + (5 + size (advance n (g.ren KRen.wk) y) + 1 +
      size (nextBit (c.ren KRen.wk) x) + 1) + 1 ≤ _
    have h := ih (g.ren KRen.wk) y
    rw [size_ren,show size y = 1 from rfl] at h
    unfold g at h ⊢
    rw [digit_size,size_ren,size_ren,show size x = 1 from rfl] at h
    rw [next_size,size_ren,show size x = 1 from rfl]
    omega

def imageCost (n : Nat) := 80*n+23

theorem shift_size (n : Nat) : size (shift n .top) ≤ imageCost n := by
  have e := advance_size (reg n) (bit _ true)
  rw [show size (reg n) = 1 from rfl,show size (bit (ctx n) true) = 5 from rfl,
    Nat.add_comm (3*1+4*5)] at e
  exact e

end TLCA12.Offset.Pattern.Parameter.Linear
