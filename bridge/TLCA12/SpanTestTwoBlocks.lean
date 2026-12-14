import TLCA12.SpanTestExample

/-! Both parameter blocks are indispensable for the open-instance
test on these particular declarations, even without the equations on
the original pair of substitutions. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network PairShape

variable {P Q K W : List Kind} {r : Nat} {i : Kind}
  {X V E : Type} {G : Diagram V E X} {p : V → Option Tm} {s t : KSub K K}
  {A : V → Con K .star} {B : E → Con K .star}

namespace Example

theorem needsBound {d : KSub P P} {f : KSub Env (Q ++ P)}
    (h : Instance P Q r d (output.sub f) (input.sub f)) : Q ≠ [] := by
  intro eq
  subst Q
  obtain ⟨u,_,keep,a⟩ := h
  have id : u = KSub.identity := by
    funext j v
    exact keep v
  rw [id,Con.sub_id] at a
  have e := (arrows (U := x.sub f) (T := .arr (y.sub f) (y.sub f))
    (Y := .arr ((x.sub f).sub d) ((x.sub f).sub d)) (Z := (y.sub f).sub d) a).1
  exact noDescent _ d e

theorem needsFree {d : KSub P P} {f : KSub Env (Q ++ P)}
    (h : Instance P Q r d (output.sub f) (input.sub f)) : P ≠ [] := by
  intro eq
  subst P
  obtain ⟨u,_,_,a⟩ := h
  have id : d = KSub.identity := by funext j v; cases v
  rw [id,liftId,Con.sub_id] at a
  have e := (arrows (U := (x.sub f).sub u)
    (T := .arr ((y.sub f).sub u) ((y.sub f).sub u))
    (Y := .arr (x.sub f) (x.sub f)) (Z := y.sub f) a).2
  exact noDescent _ u e.symm

private theorem domain (n : Nat) :
    Spine.value (steps send n x) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have grow (k) : steps send (k+1) x = .arr (steps send k x) (steps send k x) := by
      induction k with
      | zero => rfl
      | succ k a => exact congrArg (Con.sub send) a
    rw [grow,Spine.value_arr,ih]

private theorem shape (n : Nat) :
    steps send n meeting = .arr (steps send (n+1) x) (.arr y y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [steps,ih]; rfl

theorem blocked (r : Nat) : PairSplit.Blocked r send meeting meeting := by
  rintro T via ⟨n,d,pos,j⟩
  have h := via.jump (fs r) j
  unfold PairSplit.Jump at h
  rw [shape,shape] at h
  have e := Spine.value_conv (arrows h).1
  rw [domain,domain] at e
  omega

end Example

end TLCA12.Offset.SpanTest
