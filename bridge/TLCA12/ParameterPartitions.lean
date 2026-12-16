import TLCA12.ParameterExpanded
import TLCA12.ParameterSuffix

/-! Split power-of-two demands between two identical bins. Remove
a smallest item and use divisibility to put it back. -/
namespace TLCA12.Offset.Pattern.Parameter.Packing
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}
open Compact Motion Sight

abbrev Items (K : List Kind) := List (Slot K)

def height (x : Slot K) := args x.1

def weight : Items K → Nat
  | [] => 0
  | x :: xs => 2^(height x) + weight xs

theorem weight_perm {xs ys : Items K} (p : xs.Perm ys) : weight xs = weight ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [weight,weight,ih]
  | swap => rw [weight,weight,weight,weight];omega
  | trans _ _ a b => exact a.trans b

theorem weight_append (xs ys : Items K) : weight (xs++ys) = weight xs + weight ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons _ _ ih => rw [List.cons_append,weight,weight,ih,Nat.add_assoc]

theorem extract (x : Slot K) (xs : Items K) :
    ∃ y ys, (x :: xs).Perm (y :: ys) ∧ ∀ z ∈ ys, height y ≤ height z := by
  induction xs generalizing x with
  | nil => exact ⟨x,[],.refl _,fun _ h => by cases h⟩
  | cons z zs ih =>
    obtain ⟨y,ys,p,h⟩ := ih z
    rcases Nat.le_total (height x) (height y) with l|l
    · refine ⟨x,y::ys,p.cons _,?_⟩
      intro u b
      rcases List.mem_cons.mp b with rfl|m
      · exact l
      · exact Nat.le_trans l (h _ m)
    · refine ⟨y,x::ys,(p.cons _).trans (.swap _ _ _),?_⟩
      intro u b
      rcases List.mem_cons.mp b with rfl|m
      · exact l
      · exact h _ m

theorem divides (l : a ≤ n) : 2^a ∣ 2^n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨_,Nat.pow_add _ _ _⟩

theorem multiple {xs : Items K} (u : ∀ z ∈ xs, a ≤ height z) : 2^a ∣ weight xs := by
  induction xs with
  | nil => exact Nat.dvd_zero _
  | cons y ys ih =>
    exact Nat.dvd_add (divides (u y List.mem_cons_self))
      (ih (fun z w => u z (List.mem_cons_of_mem _ w)))

theorem fits {x y d : Nat} (u : d ∣ x) (v : d ∣ y) (l : x < y) : d+x ≤ y := by
  obtain ⟨i,rfl⟩ := u
  obtain ⟨j,rfl⟩ := v
  have h : i+1 ≤ j := Nat.lt_of_mul_lt_mul_left l
  rw [Nat.add_comm,← Nat.mul_succ]
  exact Nat.mul_le_mul_left d h

end TLCA12.Offset.Pattern.Parameter.Packing
