import TLCA12.ParameterPermutation

/-! Reindex the cost of the two substitution columns by the orbit.
The only non-variable image is the wraparound. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}
variable {d e : Nat}

variable {A : Ty K}

theorem orbit_unit (g : Bounded 0 K) (v : (orbit s A d).Perm (home K)) :
    ∀ i < d, size (iterate s i A) = 1 := by
  intro i h
  have m : iterate s i A ∈ orbit s A d :=
    List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩
  obtain ⟨x,u⟩ := home_unit g (v.mem_iff.mp m)
  rw [u];rfl

theorem sum_same {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons];omega
  | trans _ _ u v => exact u.trans v

theorem ground_size (s : KSub K K) (g : Bounded 0 K) (x : Slot K) :
    size ((sample (Con.var x.2)).sub s) = size (s x.2) := by
  obtain ⟨i,x⟩ := x
  obtain rfl := Arity.ground (Nat.eq_zero_of_le_zero (LiftSite.bound g x))
  rfl

theorem orbit_cost (g : Bounded 0 K) (l : 0 < d) (v : (orbit s A d).Perm (home K))
    (w : iterate s d A = .arr A A) : images s (slots K) = 2*d+2 := by
  have u := orbit_unit g v
  let a := fun i => (iterate s i A).sub s
  have p := sum_same (v.map (fun y => size (y.sub s) + 1))
  rw [orbit,home,List.map_map,List.map_map] at p
  have e : images s (slots K) = ((List.range d).map (fun i => size (a i) + 1)).sum := by
    refine Eq.trans ?_ p.symm
    unfold images
    apply congrArg List.sum
    apply congrArg (fun f => (slots K).map f)
    funext x
    exact congrArg Nat.succ (ground_size s g x).symm
  rw [e]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt l)
  rw [← packed_cost]
  apply end_cost
  · intro i h
    exact u (i+1) (by omega)
  · have q : a k = .arr A A := w
    have b : size A = 1 := u 0 l
    rw [q,size,b]

theorem all_ground (g : Bounded 0 K) : header K = K.length := by
  induction K with
  | nil => rfl
  | cons i K ih =>
    have u := g i List.mem_cons_self
    obtain rfl := Arity.ground (Nat.eq_zero_of_le_zero u)
    have z := ih (fun j e => g j (List.mem_cons_of_mem _ e))
    change 1 + header K = K.length + 1
    omega

end TLCA12.Offset.Pattern.Parameter.Charge
