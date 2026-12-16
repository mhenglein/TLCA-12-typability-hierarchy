import TLCA12.ParameterSquares

/-! Allow arbitrary kinds and numbers of free variables. Compare
the optimum at orders zero to two with the rate at order three. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}
open Arity Compact
variable {n r p m : Nat} {f : Nat → Ty K} {A : Ty K}

theorem overhead (v : (((lhs n).read f).sub s).Conv ((rhs n).read f)) :
    4 * min (2^n) 3 ≤ 2*K.length + 2*Charge.header K := by
  by_cases w : K.length < 2^n
  · have b := Charge.wider v w
    obtain ⟨x,_⟩ := Charge.active v
    have a := List.length_pos_of_mem (slots_all x)
    rw [slots_length] at a
    omega
  · have z : K.length ≤ Charge.header K := context_size K
    omega

theorem lower (hn : 0 < n) (hr : r ≤ 3) (u : Raw.CostAt n r m) :
    3*n^2 + 2*n + 9 + 4 * min (2^n) 3 ≤ m := by
  obtain ⟨V,g,t,a,b,z,h,y,e⟩ := u
  have q : Charge.Bill n r g t a := ⟨b,z,h,y⟩
  have w := overhead (actual hn q.use)
  have c := Nat.le_trans (bill hn hr q) e
  omega

theorem growth (hn : 0 < n) :
    (∀ r ≤ 2, ∀ m, Raw.CostAt n r m ↔ 10*2^n + 5 ≤ m+n) ∧
    (∀ m, Raw.CostAt n 3 m → 3*n^2 + 2*n + 9 + 4 * min (2^n) 3 ≤ m) ∧
    (∀ r ≥ 3, Raw.CostAt n r (400*n^2 + 605*n + 104)) :=
  ⟨(Linear.sharp_gap hn).1,fun _ h => lower hn (Nat.le_refl _) h,(Linear.sharp_gap hn).2⟩

end TLCA12.Offset.Pattern.Parameter.Third
