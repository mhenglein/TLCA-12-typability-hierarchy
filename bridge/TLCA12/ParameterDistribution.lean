import TLCA12.ParameterResponse

/-! A second inequality trades total size against the total number
of order-two arguments, even when the budget varies among holes. -/
namespace TLCA12.Offset.Pattern.Parameter.Reuse
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Raw Compact
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K}
variable {n p q b h m : Nat} {f : Nat → Ty K}

theorem unit (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (i : Nat) (l : i < n) (ok : (f (i+1)).Fits 3) (k : Nat) :
    2^k * i ≤ leaves (f (i+1)) + (k * 2^k) * (uses (f (i+1)) + 1) := by
  have z := Nat.le_trans (Nat.pow_le_pow_left (Third.weight_hole v i l ok) (2^k))
    (tax _ (Nat.pow_pos (by decide : 0 < 2)))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.mul_assoc k] at z
  rw [Nat.mul_comm (2^k),Nat.add_comm]
  apply Nat.le_of_not_lt
  intro h
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h) z

def count (n : Nat) (f : Nat → Ty K) :=
  ((List.range (n+1)).map (fun i => uses (f i))).sum

theorem distribution (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (ok : ∀ i, (f i).Fits 3) (k : Nat) :
    2^k * n^2 ≤ fillSize n f + n + 2^k * n + 2 * (k * 2^k) * (count n f + n) := by
  have step (d : Nat) (l : d ≤ n) :
      2^k * d^2 ≤ fillSize d f + d + 2^k * d + 2 * (k * 2^k) * (count d f + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have w := ih (by omega)
      have a := unit v d l (ok _) k
      have z := Raw.binary (f (d+1))
      unfold fillSize count
      rw [@List.range_succ (d+1),List.map_append,List.map_append,List.sum_append,List.sum_append]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      have e : 2^k * (d+1)^2 = 2^k * d^2 + 2 * (2^k * d) + 2^k := by grind
      have y : 2 * (k * 2^k) * (count d f + uses (f (d+1)) + (d+1)) =
          2 * (k * 2^k) * (count d f + d) + 2 * ((k * 2^k) * (uses (f (d+1))+1)) := by grind
      rw [e,Nat.mul_succ (2^k) d]
      change _ ≤ fillSize d f + size (f (d+1)) + _ + _ +
        2 * (k * 2^k) * (count d f + uses (f (d+1)) + (d+1))
      rw [y]
      omega
  exact step n (Nat.le_refl _)

end TLCA12.Offset.Pattern.Parameter.Reuse
