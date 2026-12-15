import TLCA12.ParameterQuadratic

/-! A positive self-delay on any hole could be inserted into
the chain. This would give two different delays for one unit gain. -/
namespace TLCA12.Offset.Pattern.Parameter.Linear
open TLCA12.Cost FomegaCollapse Scheme SpanTest Mismatch Mismatch.Selector Compact Arity
variable {V W : List Kind} {i j : Kind} {n r : Nat}

variable {s t : KSub V V} {f : Nat → Ty V} {d e : Nat}

theorem unique (h : Commute s t) (p : 0 < d) (l : d < e)
    (v : Delay s t d ((lhs n).read f) ((rhs n).read f))
    (w : Delay s t e ((lhs n).read f) ((rhs n).read f)) : False := by
  have g := (unwrap (f := f) (n := n) h w).gain h
  have u := (unwrap (f := f) (n := n) h v).gain h
  have a : 0 < 2^n := Nat.pow_pos (by decide)
  exact g.unique u (Nat.mul_pos p a) (Nat.mul_lt_mul_of_pos_right l a)

theorem no_wait (h : Commute s t) (p : 0 < d)
    (v : Delay s t d ((lhs n).read f) ((rhs n).read f))
    (i : Nat) (l : i ≤ n) (z : 0 < e) : ¬ Delay s t e (f i) (f i) := by
  intro step
  induction n generalizing d with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero l
    exact unique (n := 0) (f := f) h p (show d < e+d by omega) v (step.chain h v)
  | succ n ih =>
    simp only [lhs,rhs,Form.read] at v
    obtain ⟨left,right⟩ := v.split
    have u := left.chain h right
    by_cases a : i = n+1
    · subst i
      have w := (left.chain h step).chain h right
      exact unique (n := n) (f := f) h (by omega : 0 < d+d) (by omega : d+d < d+e+d) u w
    · exact ih (by omega : 0 < d+d) u (by omega)

theorem sensitive (h : Commute s t) (v : Pairs.Holds f s t (lhs n) (rhs n))
    (i : Nat) (l : i ≤ n) : ¬ ((f i).sub s).Conv ((f i).sub t) :=
  no_wait (n := n) (f := f) h (Nat.succ_pos 0) v i l (Nat.succ_pos 0)

end TLCA12.Offset.Pattern.Parameter.Linear
