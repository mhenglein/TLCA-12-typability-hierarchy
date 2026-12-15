import TLCA12.ParameterClock

/-! An active array at time zero is a list of proper entries.
Its two readings are exactly the patterns of the question. -/
namespace TLCA12.Offset.Pattern.Parameter.Motion
open TLCA12.Cost FomegaCollapse Spine Scheme SpanTest Mismatch Mismatch.Selector Compact
variable {V W Z K : List Kind} {i j k : Kind}
variable {a b h jn n m p q r u L : Nat}

variable {s t : KSub K K} {f : Nat → Ty K} {c : Nat}

def Light (c : Nat) (A : Ty K) := A.Fits 2 ∧ size A + 1 ≤ c

theorem Light.raise {A : Ty K} (x : Light c A) (l : c ≤ m) : Light m A :=
  ⟨x.1,Nat.le_trans x.2 l⟩

theorem Light.pair {A B : Ty K} (x : Light c A) (y : Light c B) :
    Light (2*c) (.arr A B) := by
  have := x.2
  have := y.2
  exact ⟨⟨x.1,y.1⟩,by rw [size];omega⟩

def add (n : Nat) (f : Nat → Ty K) (A : Ty K) := fun i => if i = n+1 then A else f i

theorem added (n : Nat) (f : Nat → Ty K) (A : Ty K) :
    (lhs (n+1)).read (add n f A) = .arr ((lhs n).read f) A ∧
    (rhs (n+1)).read (add n f A) = .arr A ((rhs n).read f) := by
  have u : (lhs n).read (add n f A) = (lhs n).read f ∧
      (rhs n).read (add n f A) = (rhs n).read f :=
    reads (fun i e => ite_eq_right (by omega : i ≠ n+1))
  have v : add n f A (n+1) = A := ite_eq_left rfl
  simp only [lhs,rhs,Form.read,u.1,u.2,v,and_self]

theorem added_ok (u : ∀ i, Light c (f i)) {A : Ty K}
    (v : Light c A) (n i : Nat) : Light c (add n f A i) := by
  unfold add
  split
  · exact v
  · exact u _

theorem at_zero {x : (rest n).Val K} (o : (rest n).fits h c x) :
    ∃ f : Nat → Ty K, (∀ i, Light (c+1) (f i)) ∧
      (lhs n).read f = comb false n x ∧ (rhs n).read f = comb true n x := by
  induction n with
  | zero => exact ⟨fun _ => x,fun _ => ⟨o.2.1,Nat.succ_le_succ o.2.2⟩,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨f,y,u,v⟩ := ih o.2
    refine ⟨add n f x.1,added_ok y ⟨o.1.2.1,Nat.succ_le_succ o.1.2.2⟩ n,?_⟩
    have e := added n f x.1
    rw [e.1,e.2,u,v]
    exact ⟨rfl,rfl⟩

end TLCA12.Offset.Pattern.Parameter.Motion
