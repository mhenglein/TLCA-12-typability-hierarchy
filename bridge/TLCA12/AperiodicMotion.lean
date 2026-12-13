/-! The SMART transition rules of Cassaigne, Ollinger and Torres-Avilés
in relative coordinates. The P orientation points right for p and left
for q. The D orientation points right for d and left for b. Thus each
predicate sees the stack behind the head, its symbol, then the stack
ahead. Changing orientation interchanges the two stacks. -/
namespace TLCA12.Offset.Aperiodic.Smart

inductive Sym where
  | z | o | t
  deriving DecidableEq

open Sym
abbrev Str := Nat → Sym
def push (a : Sym) (u : Str) : Str
  | 0 => a
  | i+1 => u i

def zeros : Nat → Str → Str
  | 0,u => u
  | n+1,u => push z (zeros n u)

theorem zeros_succ (n : Nat) (u : Str) : zeros (n+1) u = zeros n (push z u) := by
  induction n with
  | zero => rfl
  | succ i ih => exact congrArg (push z) ih

theorem split (u : Str) : ∃ a v, u = push a v := by
  refine ⟨u 0,fun i => u (i+1),?_⟩
  funext i
  cases i <;> rfl

structure Closed where
  P : Str → Sym → Str → Prop
  D : Str → Sym → Str → Prop
  d0 : ∀ {a x y}, D (push a x) z y → D (push o y) a x
  dp : ∀ {s a x y}, s ≠ z → D (push a x) s y → P (push s y) a x
  p0 : ∀ {a x y}, P x z (push a y) → D (push t x) a y
  p1 : ∀ {a x y}, P x o (push a y) → D (push z x) a y
  p2 : ∀ {a x y}, P (push a x) t y → P (push z y) a x

/-- The two bounded searches. The P case also records the visit
to the last zero just before crossing the positive symbol. -/
structure Searches (C : Closed) : Prop where
  D : ∀ (n : Nat) {s x a y}, s ≠ z →
    C.D (push s x) z (zeros n (push a y)) → C.D (zeros (n+1) (push s x)) a y
  P : ∀ (n : Nat) {s x y}, s ≠ z →
    C.P x z (zeros n (push s y)) →
    C.P (zeros (n+1) x) s y ∧ C.P (zeros n x) z (push s y)

end TLCA12.Offset.Aperiodic.Smart
