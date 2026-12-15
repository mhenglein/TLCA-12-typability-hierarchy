import TLCA12.ParameterExpand

/-! Normalization exposes a full diagonal under the left reading.
No order restriction. The depth records only traversals of arrows. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {n p q d : Nat} {f : Nat → Ty K} {A B : Ty K}

inductive Below (A : Ty K) : Nat → Ty K → Prop where
  | here : Below A 0 A
  | left {n B C} : Below A n B → Below A (n+1) (.arr B C)
  | right {n B C} : Below A n C → Below A (n+1) (.arr B C)

theorem Delay.take (h : Commute s t) (u : Delay s t d A B)
    (p q : Nat) (hq : d ≤ q) :
    nf (walk s t B p q) = nf (walk s t A (p+d) (q-d)) := by
  have e := Graph.Observe.conv t (q-d)
    ((commute_iter h B p d).symm.trans (Graph.Observe.conv s p (Con.Conv.symm u)))
  rw [iter_add,iter_add,Nat.add_sub_of_le hq,Nat.add_comm d p] at e
  exact nf_eq e

theorem walk_arr (s t : KSub K K) (p q : Nat) (A B : Ty K) :
    nf (walk s t (.arr A B) p q) = .arr (nf (walk s t A p q)) (nf (walk s t B p q)) := by
  simp only [walk,Graph.Observe.arr,nf_arr]

theorem subtrees (h : Commute s t)
    (u : Delay s t d ((lhs n).read f) ((rhs n).read f))
    (p q : Nat) (hq : d * 2^n ≤ q+d) (i : Nat) (hi : i < 2^n) :
    Below (nf (walk s t (f 0) (p+d*i) (q-d*i))) n
      (nf (walk s t ((lhs n).read f) p q)) := by
  induction n generalizing d p q i with
  | zero =>
    rw [Nat.pow_zero] at hi
    obtain rfl : i = 0 := by omega
    rw [Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    exact .here
  | succ n ih =>
    rw [lhs,rhs,Form.read,Form.read,Form.read,Form.read] at u
    rw [lhs,Form.read,Form.read,walk_arr]
    have inner := u.split.1.chain h u.split.2
    rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two] at hq
    rw [Nat.pow_succ] at hi
    have l : d+d ≤ (d+d)*2^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    let j := i / 2
    have hj : j < 2^n := by unfold j; omega
    rcases (show i = j+j ∨ i = j+j+1 by unfold j; omega) with e|e
    · apply Below.left
      rw [e,Nat.mul_add,← Nat.add_mul]
      exact ih inner p q (by omega) j hj
    · apply Below.right
      rw [u.split.1.take h p q (by omega),e,Nat.mul_succ,Nat.mul_add,← Nat.add_mul,
        Nat.add_comm ((d+d)*j),← Nat.add_assoc,Nat.sub_add_eq]
      exact ih inner (p+d) (q-d) (by omega) j hj

end TLCA12.Offset.Pattern.Parameter
