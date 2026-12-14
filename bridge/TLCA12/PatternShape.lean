/-! A finite arrow expression may mention the same hole more than once. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}

inductive Shape (V : Type)
  | base
  | var : V → Shape V
  | arr : Shape V → Shape V → Shape V

namespace Shape

def fold (z : X) (op : X → X → X) (f : V → X) : Shape V → X
  | .base => z
  | .var v => f v
  | .arr a b => op (fold z op f a) (fold z op f b)

def All (f : V → Prop) : Shape V → Prop
  | .base => True
  | .var v => f v
  | .arr a b => All f a ∧ All f b

variable {a : Shape V} {z : X} {op : X → X → X} {f g : V → X} {P : V → Prop}

theorem fold_congr (p : All P a) (e : ∀ v, P v → f v = g v) :
    fold z op f a = fold z op g a := by
  induction a with
  | base => rfl
  | var v => exact e _ p
  | arr a b ha hb => rw [fold,ha p.1,hb p.2,fold]

theorem All.fold {R : X → Prop} (p : All P a) (opok : ∀ x y, R x → R y → R (op x y))
    (hz : R z) (vok : ∀ v, P v → R (f v)) : R (a.fold z op f) := by
  induction a with
  | base => exact hz
  | var v => exact vok _ p
  | arr a b ha hb => exact opok _ _ (ha p.1) (hb p.2)

theorem through (g : X → Y) (p : Y → Y → Y) (h : ∀ x y, g (op x y) = p (g x) (g y))
    (a : Shape V) (f : V → X) :
    g (a.fold z op f) = a.fold (g z) p (fun v => g (f v)) := by
  induction a with
  | var v | base => rfl
  | arr a b ha hb => rw [fold,h,ha,hb,fold]

end Shape

structure Rules (V : Type) where
  sign : V → Bool
  rhs : V → Shape V

def Earlier (R : Rules V) (l : V → Nat) (v w : V) : Prop :=
  l w < l v ∨ (l w = l v ∧ R.sign w = R.sign v)

def Levels (R : Rules V) (l : V → Nat) := ∀ v, (R.rhs v).All (Earlier R l v)

end TLCA12.Offset.Pattern
