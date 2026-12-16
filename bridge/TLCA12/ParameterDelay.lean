import TLCA12.ParameterCount
import TLCA12.PatternSize

/-! Cancellation at one new pair of arrow roots doubles a delay.
Commutation is used only at the type filling the intervening hole. -/
namespace TLCA12.Offset.Pattern.Parameter
open FomegaCollapse Spine Scheme SpanTest
variable {K : List Kind} {s t : KSub K K}

variable {A B C D : Ty K} {d e : Nat}

def Delay (s t : KSub K K) (d : Nat) (A B : Ty K) :=
  (iterate s d A).Conv (iterate t d B)

theorem Delay.chain (h : Commute s t) (u : Delay s t d A B)
    (v : Delay s t e B C) : Delay s t (d+e) A C := by
  have c := (Graph.Observe.conv s e u).trans
    ((commute_iter h B e d).trans (Graph.Observe.conv t d v))
  rw [iter_add,iter_add,Nat.add_comm e d] at c
  exact c

theorem Delay.split (h : Delay s t d (.arr A B) (.arr C D)) :
    Delay s t d A C ∧ Delay s t d B D := by
  rw [Delay,Graph.Observe.arr,Graph.Observe.arr] at h
  exact h.arr_inj

theorem Delay.gain (h : Commute s t) (u : Delay s t d A (.arr B A)) :
    Jump (trace s t A) d 0 1 := by
  refine ⟨0,?_⟩
  intro p q _ _
  have c := Graph.Observe.conv t q
    ((Graph.Observe.conv s p u).trans (commute_iter h (.arr B A) p d))
  rw [iter_add,iter_add,Nat.add_comm d p,Nat.add_comm d q,
    Graph.Observe.arr,Graph.Observe.arr] at c
  exact value_conv c

/-- The left pattern starts with the shared hole 0. At each layer
the fresh hole lies on opposite sides of the two new arrows. -/
def lhs : Nat → Form Nat
  | 0 => .hole 0
  | n+1 => .arr (lhs n) (.hole (n+1))

def rhs : Nat → Form Nat
  | 0 => .arr (.hole 0) (.hole 0)
  | n+1 => .arr (.hole (n+1)) (rhs n)

theorem arrows_count (n : Nat) :
    Pairs.count (lhs n) + Pairs.count (rhs n) = 2*n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lhs,rhs,Pairs.count]
    omega

variable {f : Nat → Ty K} {n r : Nat}

theorem unwrap (h : Commute s t)
    (u : Delay s t d ((lhs n).read f) ((rhs n).read f)) :
    Delay s t (d * 2^n) (f 0) (.arr (f 0) (f 0)) := by
  induction n generalizing d with
  | zero => rw [Nat.pow_zero,Nat.mul_one]; exact u
  | succ n ih =>
    rw [lhs,rhs,Form.read,Form.read] at u
    rw [Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two]
    exact ih (u.split.1.chain h u.split.2)

theorem lower (lo : Bounded 1 K) (h : Commute s t)
    (u : Pairs.Holds f s t (lhs n) (rhs n)) : 2^n ≤ K.length := by
  have a := unwrap (n := n) (f := f) (d := 1) h u
  rw [Nat.one_mul] at a
  exact unit_bound lo h (a.gain h)

/-- For a genuine variable use we need both outer arrows. This inversion
retains all the input data, in particular the context whose length we count. -/
theorem from_use (hn : 0 < n)
    (u : Ranked r [((lhs n).read f).sub s] (.var 0) (((rhs n).read f).sub t)) :
    Pairs.Holds f s t (lhs n) (rhs n) := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [lhs,rhs,Form.read,Con.sub] at u
    exact .arr (arrows u).1 (arrows u).2

theorem lower_use (lo : Bounded 1 K) (h : Commute s t) (hn : 0 < n)
    (u : Ranked r [((lhs n).read f).sub s] (.var 0) (((rhs n).read f).sub t)) :
    2^n ≤ K.length :=
  lower lo h (from_use hn u)

end TLCA12.Offset.Pattern.Parameter
