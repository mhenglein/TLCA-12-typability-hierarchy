import TLCA12.ParameterProduct

/-! Each hole must name all phases of a smaller instance.
The order restriction is on the expression under inspection. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}
open Arity Compact
variable {n r p m : Nat} {f : Nat → Ty K} {A : Ty K}

theorem cancel (v : (((lhs (n+1)).read f).sub s).Conv ((rhs (n+1)).read f)) :
    (((lhs n).read f).sub (sq s)).Conv ((rhs n).read f) ∧
    (f (n+1)).Conv (((lhs n).read f).sub s) := by
  simp only [lhs,rhs,Form.read,Con.sub] at v
  rw [sq_sub]
  exact ⟨(v.arr_inj.1.sub s).trans v.arr_inj.2,v.arr_inj.1.symm⟩

theorem weight_shift {A : Ty K} (c : Commute s t) (v : Pairs.Holds f s t (lhs n) (rhs n))
    (e : A.Conv (iterate t (2^n) ((lhs n).read f))) (ok : A.Fits 3) :
    2^n ≤ weight A := by
  obtain ⟨D,l,g⟩ := dictionary c ok
  exact Nat.le_trans (Charge.distinct c v e g) l

theorem weight_fixed {A : Ty K} (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (e : A.Conv ((lhs n).read f)) (ok : A.Fits 3) : 2^n ≤ weight A := by
  apply weight_shift (f := f) (s := s) (t := KSub.identity) _ _ _ ok
  · intro Z
    rw [Con.sub_id,Con.sub_id]
    exact .refl _
  · rw [Pairs.Holds,Con.sub_id];exact v
  · have z (a : Ty K) (d : Nat) : iterate KSub.identity d a = a := by
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ,Con.sub_id,ih]
    rw [z];exact e

theorem weight_hole (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (i : Nat) (l : i < n) (ok : (f (i+1)).Fits 3) :
    2^i ≤ weight (f (i+1)) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,g⟩ := cancel v
    by_cases d : i = n
    · subst i
      apply weight_fixed (n := n) (f := fun x => (f x).sub s) (s := sq s) _ _ ok
      · rw [read_sub,read_sub,sq_sub]
        have z := a.sub s
        rw [sq_sub] at z
        exact z
      · rw [read_sub];exact g
    · exact ih a (by omega)

theorem from_weight (y : 2^n ≤ weight A) :
    n+1 ≤ leaves A ∧ 2*n + 1 ≤ size A := by
  have z : 2^(n+1) ≤ 2^leaves A := by
    rw [Nat.pow_succ']
    exact Nat.le_trans (Nat.mul_le_mul_left 2 y) (major A)
  have a : n+1 ≤ leaves A := by
    by_cases c : leaves A < n+1
    · have e := Nat.pow_lt_pow_right (by decide : 1 < 2) c
      omega
    · omega
  have := Raw.binary A
  exact ⟨a,by omega⟩

theorem size_shift (h : Commute s t) (v : Pairs.Holds f s t (lhs n) (rhs n))
    (b : A.Conv (iterate t (2^n) ((lhs n).read f))) (ok : A.Fits 3) :
    n+1 ≤ leaves A ∧ 2*n + 1 ≤ size A :=
  from_weight (weight_shift h v b ok)

theorem each (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (i : Nat) (l : i < n) (ok : (f (i+1)).Fits 3) :
    i+1 ≤ leaves (f (i+1)) ∧ 2*i+1 ≤ size (f (i+1)) :=
  from_weight (weight_hole v i l ok)

end TLCA12.Offset.Pattern.Parameter.Third
