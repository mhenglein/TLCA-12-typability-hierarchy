import TLCA12.ParameterRecode

/-! Polynomial price accounting for a single register of arity n+2.
These are sufficient bounds with no assertion of optimal degree. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

theorem image_bound (v : b ≤ 6*(n+1)^3) (l : a ≤ 20*(n+1)^2) :
    Table.price (n+2) b a ≤ 2200*(n+1)^6 := by
  have z := Nat.mul_le_mul v
    (Nat.mul_le_mul l (show 6*(n+2)+1 ≤ 13*(n+1) by omega))
  have w := Nat.mul_le_mul (Nat.mul_le_mul (show n+2 ≤ 2*(n+1) by omega) v)
    (show 16*(n+2)+12 ≤ 44*(n+1) by omega)
  have e : 6*(n+1)^3 * (20*(n+1)^2 * (13*(n+1))) = 1560*(n+1)^6 := by grind
  have g : 2*(n+1)*(6*(n+1)^3)*(44*(n+1)) = 528*(n+1)^5 := by grind
  rw [e] at z
  rw [g] at w
  have u := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 5 ≤ 6)
  have t := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 1 ≤ 6)
  rw [Nat.pow_one] at t
  unfold Table.price
  omega

theorem total_bound (n : Nat) :
    amount n 1 (13*(n+1)) (2200*(n+1)^6) (728*(n+1)^3) ≤ 2^23*(n+1)^10 := by
  have e : amount n 1 (13*(n+1)) (2200*(n+1)^6) (728*(n+1)^3) =
      6406400*(n+1)^10 + 1601600*(n+1)^9 + 4400*(n+1)^6 +
        728*(n+1)^4 + 43*(n+1) + 1 := by
    unfold amount
    grind
  have a := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 9 ≤ 10)
  have b := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 6 ≤ 10)
  have c := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 4 ≤ 10)
  have d := Nat.pow_le_pow_right (by omega : 0 < n+1) (by decide : 1 ≤ 10)
  rw [Nat.pow_one] at d
  rw [e]
  omega

theorem priced {s t : KSub K K} {f : Nat → Ty K} (h : Machine q a s t)
    (v : K.length ≤ 6*(n+1)^3) (z : mass K ≤ 2^(n+2)) (l : a ≤ 20*(n+1)^2)
    (o : ∀ i, Light (56*(n+1)^2) (f i)) (e : Pairs.Holds f s t (lhs n) (rhs n)) :
    Within n (ctx (n+2)) (2^23*(n+1)^10) := by
  obtain ⟨S,T,g,d,w,y⟩ := pack h z o e
  have i : 0 < Table.price (n+2) K.length a := by unfold Table.price;omega
  have u : 56*(n+1)^2 * (6*(n+2)+1) ≤ 728*(n+1)^3 := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (show 6*(n+2)+1 ≤ 13*(n+1) by omega))
    exact Nat.le_of_eq (by grind)
  exact (charged d i (Nat.le_refl 1) (by omega) (image_bound v l)
    (fun j => (w j).raise u) y).raise (total_bound n)

end TLCA12.Offset.Pattern.Parameter.Packing
