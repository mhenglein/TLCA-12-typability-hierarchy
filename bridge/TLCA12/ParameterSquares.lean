import TLCA12.ParameterPerHole

/-! Every suffix of the system independently charges its own
written filling. The odd increments sum to a square. -/
namespace TLCA12.Offset.Pattern.Parameter.Third
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
variable {M N : Nat}
open Arity Compact
variable {n r p m : Nat} {f : Nat → Ty K} {A : Ty K}

theorem filling (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (ok : ∀ i, (f i).Fits 3) : n^2 + 1 ≤ fillSize n f := by
  have step (d : Nat) (l : d ≤ n) : d^2 + 1 ≤ fillSize d f := by
    induction d with
    | zero => exact Nat.le_trans (leaves_pos _) (leaves_cost (f 0))
    | succ d ih =>
      have u := ih (by omega)
      have w := (each v d l (ok _)).2
      unfold fillSize at *
      rw [@List.range_succ (d+1),List.map_append,List.sum_append]
      have e : (d+1)^2 + 1 = d^2 + 1 + (2*d+1) := by
        simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
        omega
      rw [e]
      exact Nat.add_le_add u w
  exact step n (Nat.le_refl _)

theorem endpoints (v : (((lhs n).read f).sub s).Conv ((rhs n).read f))
    (ok : ∀ i, (f i).Fits 3) (fs : ∀ i, ((f i).sub s).Fits 3) :
    n^2 + n + 1 ≤ size (((lhs n).read f).sub s) ∧
    n^2 + n + 3 ≤ size ((rhs n).read f) := by
  have e : (((lhs n).read (fun x => (f x).sub s)).sub s).Conv
      ((rhs n).read (fun x => (f x).sub s)) := by
    rw [read_sub,read_sub]
    exact v.sub s
  rw [← read_sub,left_size,right_size,left_size]
  have x := filling v ok
  have y := filling e fs
  have z := Nat.le_trans (leaves_pos _) (leaves_cost (f 0))
  omega

theorem bill (hn : 0 < n) (hr : r ≤ 3) (u : Charge.Bill n r f s p) :
    3*n^2 + 2*n + 9 + 2*K.length + 2*Charge.header K ≤ Charge.total n f s p := by
  have v := actual hn u.use
  have ok (i) := (u.2.1 i).mono hr
  have fs (i) := ((u.2.1 i).sub u.2.2.1).mono hr
  have x := filling v ok
  have y := endpoints v ok fs
  have z := Charge.image_floor v
  have a := Charge.final_line u.2.2.2
  unfold Charge.initial Charge.finalTy at a
  rw [Charge.total,Charge.data]
  omega

end TLCA12.Offset.Pattern.Parameter.Third
