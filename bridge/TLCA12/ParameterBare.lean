import TLCA12.ParameterEquality

/-! Equality without conversion determines every middle hole and
the final wrap by literal iteration of the moving action. -/
namespace TLCA12.Offset.Pattern.Parameter.Charge
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Raw
variable {K V W : List Kind} {i j k : Kind} {s t : KSub K K} {D : List (Ty K)}
open Compact
variable {n r m p : Nat} {f : Nat → Ty K}
variable {d e : Nat}

def Bare (s : KSub K K) (f : Nat → Ty K) (n e : Nat) :=
  iterate s e ((lhs n).read f) = (rhs n).read f

theorem Bare.down (u : Bare s f (n+1) e) :
    Bare s f n (e+e) ∧ f (n+1) = iterate s e ((lhs n).read f) := by
  rw [Bare,lhs,rhs,Form.read,Form.read,Form.read,Form.read,Graph.Observe.arr] at u
  obtain ⟨a,b⟩ := Con.arr.inj u
  exact ⟨by rw [Bare,← iter_add,a,b],a.symm⟩

theorem Bare.wrap (u : Bare s f n e) :
    iterate s (e * 2^n) (f 0) = .arr (f 0) (f 0) := by
  induction n generalizing e with
  | zero => rw [Nat.pow_zero,Nat.mul_one];exact u
  | succ n ih =>
    rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two]
    exact ih u.down.1

theorem Bare.middle (u : Bare s f n e) {i : Nat} (l : i < n) :
    f (i+1) = iterate s (e * 2^(n-(i+1))) ((lhs i).read f) := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    by_cases a : i = n
    · subst i
      rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one]
      exact u.down.2
    · rw [show n+1-(i+1) = (n-(i+1))+1 by omega,Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two]
      exact ih u.down.1 (by omega)

def mass (s : KSub K K) (f : Nat → Ty K) (n a : Nat) :=
  size (iterate s a ((lhs n).read f)) + 1

theorem Bare.sum (u : Bare s f (n+1) e) (a : Nat) :
    mass s f (n+1) a = mass s f n a + mass s f n (e+a) := by
  simp only [mass,lhs,Form.read,Graph.Observe.arr,size,u.down.2,iter_add]
  omega

theorem Bare.min (u : Bare s f n e) (a : Nat) : 2*2^n ≤ mass s f n a := by
  induction n generalizing e a with
  | zero =>
    have p := leaves_pos (iterate s a (f 0))
    have q := leaves_cost (iterate s a (f 0))
    change 2 ≤ size (iterate s a (f 0)) + 1
    omega
  | succ n ih =>
    rw [u.sum,Nat.pow_succ]
    have h := ih u.down.1 a
    have k := ih u.down.1 (e+a)
    omega

end TLCA12.Offset.Pattern.Parameter.Charge
