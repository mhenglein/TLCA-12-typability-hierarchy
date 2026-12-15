import TLCA12.ParameterOrbit

/-! Exact description of the minimizing certificates at every
order bound through two, up to the ordering of the free names. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}
variable {d e : Nat}

structure Cycle (n : Nat) (f : Nat → Ty K) (s : KSub K K) (p : Nat) : Prop where
  ground : Bounded 0 K
  visits : (orbit s (f 0) (2^n)).Perm (home K)
  same : initial n f s = finalTy n f
  one_line : p = line [initial n f s] (.var 0) (finalTy n f)

theorem Cycle.width (c : Cycle n f s p) : K.length = 2^n := by
  have e := c.visits.length_eq
  rw [orbit,List.length_map,List.length_range,home_length] at e
  exact e.symm

theorem Cycle.wrap (c : Cycle n f s p) :
    iterate s (2^n) (f 0) = .arr (f 0) (f 0) := by
  have u : Bare s f n 1 := c.same
  simpa only [Nat.one_mul] using u.wrap

theorem Cycle.middle (c : Cycle n f s p) {i : Nat} (l : i < n) :
    f (i+1) = iterate s (2^(n-(i+1))) ((lhs i).read f) := by
  have u : Bare s f n 1 := c.same
  simpa only [Nat.one_mul] using u.middle l

theorem Cycle.attains (c : Cycle n f s p) : total n f s p + n = 10*2^n + 5 := by
  have d := Nat.pow_pos (by decide : 0 < 2) (n := n)
  have g := c.ground
  have v := c.visits
  have b : Bare s f n 1 := c.same
  have z := orbit_unit g v
  have a : size (f 0) = 1 := z 0 d
  have l := b.single.mpr z
  have r : p = header K + 2*size ((rhs n).read f) + 2 := by
    rw [c.one_line,c.same]
    simp only [line,header,finalTy,Tm.nodes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  rw [total,data,orbit_cost g d v c.wrap,r,all_ground g,c.width,right_size,a]
  rw [left_size] at l ⊢
  omega

theorem rigidity (hn : 0 < n) (hr : r ≤ 2) (u : Bill n r f s p) :
    total n f s p + n = 10*2^n + 5 ↔ Cycle n f s p := by
  refine ⟨fun e => ?_,Cycle.attains⟩
  have h := tight_bill hn hr u e
  exact ⟨h.ground,orbit_perm h,h.bare,h.last⟩

end TLCA12.Offset.Pattern.Parameter.Charge
