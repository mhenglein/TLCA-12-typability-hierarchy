import TLCA12.SpanTestSource

/-! Reading back a rendered tree recovers its syntax, including the distance of each local binder. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

def rise : Tree X → Tree X
  | .idx n => .idx (n+1)
  | A => A

def liftReader (r : Var K → Tree X) : Var (.star :: K) → Tree X
  | .top => .idx 0
  | .old x => rise (r x)

def inspect : {K : List Kind} → (Var K → Tree X) → Ty K → Tree X
  | _,r,.var x => r x
  | _,r,.arr A B => .arr (inspect r A) (inspect r B)
  | _,r,.all .star A => .all (inspect (liftReader r) A)
  | _,_,.all (.arr _ _) _ | _,_,.ap _ _ => unitTy

structure Reads (n : Nat) (f : X → Ty K) (b : Nat → Ty K) (r : Var K → Tree X) : Prop where
  free : ∀ x, ∃ y, f x = .var y ∧ r y = leaf x
  localIdx : ∀ i, i < n → ∃ y, b i = .var y ∧ r y = Tree.idx i

variable {f : X → Ty K} {b : Nat → Ty K} {r : Var K → Tree X}

theorem Reads.step (u : Reads n f b r) :
    Reads (n+1) (higher f) (deeper b) (liftReader r) := by
  constructor
  · intro x
    obtain ⟨y,g,h⟩ := u.free x
    exact ⟨.old y,by rw [higher,g]; rfl,by rw [liftReader,h]; rfl⟩
  · intro i hi
    cases i with
    | zero => exact ⟨.top,rfl,rfl⟩
    | succ i =>
      obtain ⟨y,g,h⟩ := u.localIdx i (by omega)
      exact ⟨.old y,by rw [deeper,g]; rfl,by rw [liftReader,h]; rfl⟩

theorem Reads.back (u : Reads n f b r) {A : Tree X} (g : Closed n A) :
    inspect r (render f b A) = A := by
  induction A generalizing n K with
  | leaf x =>
    obtain ⟨y,a,d⟩ := u.free x
    rw [render,a,inspect,d]
  | idx i =>
    obtain ⟨y,a,d⟩ := u.localIdx i g
    rw [render,a,inspect,d]
  | arr _ _ l t => rw [render,inspect,l u g.1,t u g.2]
  | all _ a => rw [render,inspect,a u.step g]

theorem faithful {A B : Tree (Var K)} (a : Closed 0 A) (b : Closed 0 B)
    (h : write (put K) A = write (put K) B) : A = B := by
  have u : Reads 0 (put K) (fun _ => defaultTy K) leaf :=
    ⟨fun x => ⟨x,rfl,rfl⟩,fun _ e => (Nat.not_lt_zero _ e).elim⟩
  unfold write at h
  exact (u.back a).symm.trans ((congrArg (inspect leaf) h).trans (u.back b))

end TLCA12.Offset.SpanTest
