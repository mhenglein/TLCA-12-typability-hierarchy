import TLCA12.SpanTestNatural

/-! Every constructor fitting order zero has a first-order spelling, also under a string of local binders. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Tree

variable {X Y : Type} {K W P Q : List Kind} {i : Kind} {n : Nat}

def Covers (n : Nat) (f : X → Ty K) (b : Nat → Ty K) :=
  ∀ y : Var K, (∃ x, f x = .var y) ∨ ∃ i, i < n ∧ b i = .var y

variable {f : X → Ty K} {b : Nat → Ty K}

theorem Covers.step (c : Covers n f b) : Covers (n+1) (higher f) (deeper b) := by
  intro y
  cases y with
  | top => exact .inr ⟨0,Nat.succ_pos _,rfl⟩
  | old z =>
    rcases c z with ⟨x,r⟩|⟨i,l,r⟩
    · exact .inl ⟨x,by rw [higher,r]; rfl⟩
    · exact .inr ⟨i+1,Nat.succ_lt_succ l,by rw [deeper,r]; rfl⟩

theorem atStar (h : i.order ≤ 0) : i = .star := by
  cases i with
  | star => rfl
  | arr => simp [Kind.order] at h

def Written (n : Nat) (f : X → Ty K) (b : Nat → Ty K) : {i : Kind} → Con K i → Prop
  | .star, A => ∃ T, Closed n T ∧ render f b T = A
  | .arr _ _, _ => False

theorem represents (A : Con K i) (a : A.Fits 0) (c : Covers n f b) :
    Written n f b A := by
  induction A generalizing n with
  | @var _ j y =>
    obtain rfl := atStar a.order
    rcases c y with ⟨x,h⟩|⟨i,g,h⟩
    · exact ⟨leaf x,trivial,h⟩
    · exact ⟨Tree.idx i,g,h⟩
  | ap => exact (Kind.noConfusion (atStar a.1.order))
  | lam => exact (Kind.noConfusion (atStar a.order))
  | arr _ _ l r =>
    obtain ⟨T,t,g⟩ := l a.1 c
    obtain ⟨U,u,h⟩ := r a.2 c
    exact ⟨arr T U,⟨t,u⟩,by rw [render,g,h]⟩
  | all j B v =>
    obtain rfl := atStar (i := j) a.1
    obtain ⟨T,t,g⟩ := v a.2 c.step
    exact ⟨Tree.all T,t,by rw [render,g]⟩

def put (K : List Kind) (x : Var K) : Ty K := .var x

theorem onto {A : Ty K} (a : A.Fits 0) : ∃ T, Closed 0 T ∧ write (put K) T = A :=
  represents A a (f := put K) (b := fun _ => defaultTy K) (fun y => .inl ⟨y,rfl⟩)

end TLCA12.Offset.SpanTest
