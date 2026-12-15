import TLCA12.ParameterComb

/-! One extra hole halves a path. The new arrows join the two
halves pointwise. A price including the last unit doubles exactly. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

variable {s t : KSub K K} {f : Nat → Ty K} {c : Nat}

structure Path (s t : KSub K K) (f : Nat → Ty K) (n L c : Nat)
    (A : Nat → Ty K) : Prop where
  fills : ∀ i, Light c (f i)
  small : ∀ i ≤ L, Light c (A i)
  left : (lhs n).read f = A 0
  right : (rhs n).read f = A L
  edge : ∀ p < L, ((A p).sub s).Conv ((A (p+1)).sub t)

variable {A : Nat → Ty K}

theorem halve (e : Path s t f n (2*L) c A) :
    Path s t (add n f (A L)) (n+1) L (2*c) (fun p => .arr (A p) (A (p+L))) := by
  constructor
  · intro i
    exact (added_ok e.fills (e.small L (by omega)) n i).raise (by omega)
  · intro i z
    exact (e.small i (by omega)).pair (e.small (i+L) (by omega))
  · rw [(added n f (A L)).1,e.left,Nat.zero_add]
  · rw [(added n f (A L)).2,e.right,Nat.two_mul]
  · intro p l
    rw [Con.sub,Con.sub,show p+1+L = p+L+1 by omega]
    exact .arr (e.edge p (by omega)) (e.edge (p+L) (by omega))

theorem short (e : Path s t f n (2^m) c A) :
    ∃ g : Nat → Ty K, (∀ i, Light (2^m*c) (g i)) ∧
      (((lhs (n+m)).read g).sub s).Conv (((rhs (n+m)).read g).sub t) := by
  induction m generalizing n f c A with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    refine ⟨f,e.fills,?_⟩
    rw [Nat.add_zero n,e.left,e.right]
    exact e.edge 0 (by decide)
  | succ m ih =>
    rw [Nat.pow_succ'] at e
    have t := ih (halve e)
    rw [show n+1+m = n+(m+1) by omega,← Nat.mul_assoc,Nat.mul_comm (2^m) 2,
      ← Nat.pow_succ'] at t
    exact t

end TLCA12.Offset.Pattern.Parameter.Motion
