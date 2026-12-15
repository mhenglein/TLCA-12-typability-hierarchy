import TLCA12.ParameterFlat

/-! A tour of the ground variables, independent of their ordering
in the kind context. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}
variable {d e : Nat}

theorem fills_list {X : Type} {xs ys : List X} (nd : xs.Nodup)
    (sub : xs ⊆ ys) (l : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have h := List.eq_nil_of_length_eq_zero l.symm
    rw [h]
  | cons x xs ih =>
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp (sub List.mem_cons_self)
    subst ys
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have p : xs ⊆ a ++ b := by
      intro y h
      have z := List.mem_append.mp (sub (List.mem_cons_of_mem x h))
      apply List.mem_append.mpr
      rcases z with u|u
      · exact .inl u
      · rcases List.mem_cons.mp u with rfl|u
        · exact False.elim (n h)
        · exact .inr u
    have j : xs.length = (a++b).length := by
      rw [List.length_append,List.length_cons,List.length_cons] at l
      rw [List.length_append]
      omega
    exact ((ih d p j).cons x).trans List.perm_middle.symm

theorem one_symbol {A : Ty K} (h : size A = 1) : ∃ x : KVar K .star, A = .var x := by
  cases A with
  | var x => exact ⟨x,rfl⟩
  | ap f b =>
    have := leaves_pos b
    have := leaves_cost b
    rw [size] at h;omega
  | arr a b =>
    have := leaves_pos a
    have := leaves_cost a
    rw [size] at h;omega
  | all i a =>
    have := kind_pos i
    rw [size] at h;omega

theorem orbit_perm (h : Tight n f s p) :
    (orbit s (f 0) (2^n)).Perm (home K) := by
  have b : Bare s f n 1 := h.bare
  have u := b.single.mp h.left
  have w := b.wrap
  rw [Nat.one_mul] at w
  refine fills_list (no_repeat w u) ?_ ?_
  · intro y v
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp v
    obtain ⟨x,e⟩ := one_symbol (u i (List.mem_range.mp l))
    rw [e]
    exact List.mem_map.mpr ⟨⟨.star,x⟩,slots_all _,rfl⟩
  · rw [orbit,List.length_map,List.length_range,home_length,h.width]

theorem home_unit (g : Bounded 0 K) {A : Ty K} (m : A ∈ home K) :
    ∃ x : KVar K .star, A = .var x := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := List.mem_map.mp m
  obtain rfl := Arity.ground (Nat.eq_zero_of_le_zero (LiftSite.bound g x))
  exact ⟨x,rfl⟩

end TLCA12.Offset.Pattern.Parameter.Charge
