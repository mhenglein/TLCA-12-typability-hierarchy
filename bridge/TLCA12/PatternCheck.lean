import TLCA12.PatternBuild

/-! A read at a given level uses equations strictly below it. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Rules
open Expr
variable {R : Rules V} {l : V → Nat} (ok : Levels R l)

def EqAt (R : Rules V) (l : V → Nat) (v : V) :=
  act (R.action l (R.sign v)) (value l v) =
    (R.rhs v).fold ground arr (fun w => act (R.action l (!R.sign v)) (value l w))

include ok

theorem recover {b : Bool} {n : Nat} (hyp : ∀ v, l v < n → R.EqAt l v) (p : V → Expr V)
    (good : ∀ w, l w < n → p w = act (R.action l b) (value l w))
    (v : V) (hv : l v < n ∨ (l v = n ∧ R.sign v = b)) :
    fill p (R.read l b v) = act (R.action l (!b)) (value l v) := by
  rw [read]
  split
  · rename_i e
    have fx : R.action l (!b) v = keep v := by simp [action,e]
    rw [value,actCall _ fx,fill]
    apply congrArg (call v)
    funext w
    split
    · rename_i a
      exact recover hyp p good w (.inl (by omega))
    · rfl
  · rename_i e
    have a : l v < n := hv.elim id fun k => (e k.2).elim
    have d : R.sign v = !b := by cases b <;> cases h : R.sign v <;> simp_all
    have h := hyp v a
    unfold EqAt at h
    rw [d,Bool.not_not] at h
    rw [h,Shape.through (fill p) arr (fun _ _ => rfl)]
    apply Shape.fold_congr (ok v)
    intro w hw
    unfold Earlier at hw
    exact good w (by omega)
termination_by l v

theorem solve (v : V) : R.EqAt l v := by
  unfold EqAt
  conv => lhs; rw [value]
  rw [act]
  conv => lhs; arg 2; simp only [action,↓reduceIte]
  rw [Shape.through (fill _) arr (fun _ _ => rfl)]
  apply Shape.fold_congr (ok v)
  intro w hw
  refine recover ok (n := l v) (fun x _ => solve x) _ ?_ w hw
  intro x hx
  simp only [hx,↓reduceIte]
termination_by l v

end Rules
end TLCA12.Offset.Pattern
