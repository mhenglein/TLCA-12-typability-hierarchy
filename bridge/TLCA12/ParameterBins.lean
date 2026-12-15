import TLCA12.ParameterPartitions

/-! The partition preserves multiplicity. No sorting or choice of
a canonical order for variables is needed. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

variable {xs : Items K}

theorem bins (l : xs.length ≤ m) (u : ∀ x ∈ xs, height x ≤ n)
    (v : weight xs ≤ 2^n + 2^n) :
    ∃ ys zs, xs.Perm (ys++zs) ∧ weight ys ≤ 2^n ∧ weight zs ≤ 2^n := by
  induction m generalizing xs with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero l)
    exact ⟨[],[],.refl _,Nat.zero_le _,Nat.zero_le _⟩
  | succ m ih =>
    cases xs with
    | nil => exact ⟨[],[],.refl _,Nat.zero_le _,Nat.zero_le _⟩
    | cons x xs =>
      obtain ⟨y,ws,p,h⟩ := extract x xs
      have j := p.length_eq
      rw [List.length_cons] at l
      rw [List.length_cons,List.length_cons] at j
      rw [weight_perm p,weight] at v
      have r : height y ≤ n := u y (p.symm.subset List.mem_cons_self)
      obtain ⟨ls,rs,b,c,d⟩ := ih (xs := ws) (by omega)
        (fun z w => u z (p.symm.subset (List.mem_cons_of_mem _ w)))
        (Nat.le_trans (Nat.le_add_left _ _) v)
      have g : ∀ z ∈ ls++rs, height y ≤ height z :=
        fun z w => h z (b.symm.subset w)
      by_cases k : weight ls < 2^n
      · exact ⟨y::ls,rs,p.trans (b.cons y),fits
          (multiple (fun z w => g z (List.mem_append_left _ w))) (divides r) k,d⟩
      · rw [weight_perm b,weight_append] at v
        have : 0 < 2^height y := Nat.pow_pos (by decide)
        exact ⟨ls,y::rs,p.trans (List.perm_cons_append_cons y b),c,fits
          (multiple (fun z w => g z (List.mem_append_right _ w))) (divides r) (by omega)⟩

theorem positive (y : Slot K) (ys : Items K) : 0 < weight (y::ys) :=
  Nat.add_pos_left (Nat.pow_pos (by decide)) _

theorem each_le {x : Slot K} (u : x ∈ xs) : 2^height x ≤ weight xs := by
  induction xs with
  | nil => cases u
  | cons y ys ih =>
    rcases List.mem_cons.mp u with rfl|m
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih m) (Nat.le_add_left _ _)

theorem each_lt {x : Slot K} (u : x ∈ xs) (l : 2 ≤ xs.length) :
    2^height x < weight xs := by
  cases xs with
  | nil => cases u
  | cons y ys =>
    rw [weight]
    rcases List.mem_cons.mp u with rfl|m
    · cases ys with
      | nil => simp at l
      | cons z zs => exact Nat.lt_add_of_pos_right (positive _ _)
    · exact Nat.lt_of_le_of_lt (each_le m) (Nat.lt_add_of_pos_left (Nat.pow_pos (by decide)))

end TLCA12.Offset.Pattern.Parameter.Packing
