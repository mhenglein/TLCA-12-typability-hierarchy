import TLCA12.ParameterTariff

/-! Charge both copies of the kind list. Reducing the number of
entries below the delay requires at least one kind of order two. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}

open Compact

def header (K : List Kind) := (K.map Cost.kinds).sum

theorem kind_order (i : Kind) : 2*i.order + 1 ≤ Cost.kinds i := by
  induction i with
  | star => exact Nat.le_refl _
  | arr i j u w =>
    rw [Kind.order,Cost.kinds]
    omega

theorem header_at (j : Kind) (a : j ∈ K) : K.length + 2*j.order ≤ header K := by
  induction K with
  | nil => cases a
  | cons k K ih =>
    rw [header,List.map_cons,List.sum_cons,List.length_cons]
    rcases List.mem_cons.mp a with rfl|m
    · have := kind_order j
      have := context_size K
      omega
    · have u := ih m
      rw [header] at u
      have := kind_pos k
      omega

theorem wider {f : Nat → Ty K} {n : Nat} (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (p : K.length < 2^n) : K.length + 4 ≤ header K := by
  apply Classical.byContradiction
  intro h
  have lo : Bounded 1 K := by
    intro j a
    have := header_at j a
    omega
  apply Nat.not_le_of_lt p
  apply Parameter.lower (s := s) (t := KSub.identity) (f := f) lo
  · intro A
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · rw [Pairs.Holds,Con.sub_id];exact v

theorem short_zero (a : Con K i) (p : size a < 3) : eval a (zeros K) = zero i := by
  have positive {V : List Kind} {k : Kind} (x : Con V k) : 1 ≤ size x :=
    Nat.le_trans (leaves_pos x) (leaves_cost x)
  cases a with
  | var => rfl
  | ap f b => rw [size] at p;have := positive f;have := positive b;omega
  | arr a b => rw [size] at p;have := positive a;have := positive b;omega
  | @lam _ i _ a => rw [size] at p;have := positive a;have := kind_pos i;omega
  | all i a => rw [size] at p;have := positive a;have := kind_pos i;omega

theorem active {f : Nat → Ty K} {n : Nat}
    (v : (((lhs n).read f).sub s).Conv ((rhs n).read f)) :
    ∃ x : Slot K, 3 ≤ size (s x.2) := by
  apply Classical.byContradiction
  intro a
  have z : act s (zeros K) = zeros K := by
    funext i x
    exact short_zero (s x) (Nat.lt_of_not_le (fun w => a ⟨⟨i,x⟩,w⟩))
  have h (d : Nat) : run s d (zeros K) = zeros K := by
    induction d with
    | zero => rfl
    | succ d ih => rw [run,z,ih]
  have m : Commute s KSub.identity := by
    intro C
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  have e : Delay s KSub.identity 1 ((lhs n).read f) ((rhs n).read f) := by
    change (((lhs n).read f).sub s).Conv (((rhs n).read f).sub KSub.identity)
    rw [Con.sub_id];exact v
  have u := unwrap m e
  have id (B : Ty K) (d : Nat) : iterate KSub.identity d B = B := by
    induction d with
    | zero => rfl
    | succ d ih => rw [iterate_succ,Con.sub_id,ih]
  rw [Delay,id] at u
  have w := value_conv u
  rw [value,eval_iterate,h] at w
  exact Nat.ne_of_lt (Nat.lt_succ_self _) w

end TLCA12.Offset.Pattern.Parameter.Charge
