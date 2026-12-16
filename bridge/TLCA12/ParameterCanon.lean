import TLCA12.ParameterRigidity

/-! Recognize an optimizer without referring to the sizes of
its fillings or computing the substituted endpoints. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}
variable {d e : Nat}

theorem assemble (base : iterate s (e*2^n) (f 0) = .arr (f 0) (f 0))
    (holes : ∀ i < n, f (i+1) = iterate s (e * 2^(n-(i+1))) ((lhs i).read f)) :
    Bare s f n e := by
  induction n generalizing e with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at base
    exact base
  | succ n ih =>
    have h := holes n (Nat.lt_succ_self _)
    rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one] at h
    have b : Bare s f n (e+e) := by
      rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two] at base
      apply ih base
      intro i l
      have a := holes i (by omega)
      rw [show n+1-(i+1) = (n-(i+1))+1 by omega,Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two] at a
      exact a
    rw [Bare] at b
    rw [Bare,lhs,rhs,Form.read,Form.read,Form.read,Form.read,Graph.Observe.arr,h,iter_add,b]

theorem canonical (hn : 0 < n) (hr : r ≤ 2) (u : Bill n r f s p) :
    total n f s p + n = 10*2^n + 5 ↔
      Bounded 0 K ∧ (orbit s (f 0) (2^n)).Perm (home K) ∧
      iterate s (2^n) (f 0) = .arr (f 0) (f 0) ∧
      (∀ i < n, f (i+1) = iterate s (2^(n-(i+1))) ((lhs i).read f)) ∧
      p = line [finalTy n f] (.var 0) (finalTy n f) := by
  rw [rigidity hn hr u]
  constructor
  · intro c
    exact ⟨c.ground,c.visits,c.wrap,fun _ h => c.middle h,by rw [c.one_line,c.same]⟩
  · rintro ⟨g,v,w,b,a⟩
    have q : Bare s f n 1 := assemble (by rw [Nat.one_mul];exact w)
      (fun i l => by rw [Nat.one_mul];exact b i l)
    have z : initial n f s = finalTy n f := q
    exact ⟨g,v,z,by rw [z];exact a⟩

end TLCA12.Offset.Pattern.Parameter.Charge
