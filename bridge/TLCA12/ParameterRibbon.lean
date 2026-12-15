import TLCA12.ParameterTally

/-! The ground cycle has one image of size three. Every other
entry costs one symbol in each column. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}

open TLCA12.Offset.Pattern
variable {d : Nat}

theorem packed_cost (a : Nat → Ty K) (xs : List Nat) :
    images (put a xs) (slots (Pattern.env .star xs)) =
      (xs.map (fun x => size (a x) + 1)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change size (a x) + 1 +
      (((slots (Pattern.env .star xs)).map
        (fun y => (⟨y.1,KVar.old y.2⟩ : Slot (.star :: Pattern.env .star xs)))).map
          (fun y => size (put a (x::xs) y.2) + 1)).sum = _
    rw [List.map_map,List.map_cons,List.sum_cons,← ih]
    rfl

theorem name_cost {xs : List Nat} {i : Nat} (h : i ∈ xs) :
    size (name .star xs i) = 1 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [name]
    split
    · rfl
    · rename_i z
      erw [size_ren]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm z))

theorem end_cost (a : Nat → Ty K) (pre : ∀ i < d, size (a i) = 1)
    (last : size (a d) = 3) :
    images (put a (List.range (d+1))) (slots (Pattern.env .star (List.range (d+1)))) =
      2*(d+1)+2 := by
  have first (k : Nat) (l : k ≤ d) :
      ((List.range k).map (fun i => size (a i)+1)).sum = 2*k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih (by omega)]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,pre k l]
      omega
  rw [packed_cost,List.range_succ,List.map_append,List.sum_append,first d (Nat.le_refl _)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,last]
  omega

theorem ground_cost (xs : List Nat) : header (Pattern.env .star xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + header (Pattern.env .star xs) = xs.length+1
    omega

end TLCA12.Offset.Pattern.Parameter.Charge
