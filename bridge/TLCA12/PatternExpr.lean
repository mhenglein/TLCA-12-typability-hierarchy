import TLCA12.PatternShape

/-! Applicative expressions with one proper argument slot per vertex. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}

inductive Expr (V : Type)
  | arg : V → Expr V
  | ground
  | arr : Expr V → Expr V → Expr V
  | call : V → (V → Expr V) → Expr V

namespace Expr

def fill (p : V → Expr V) : Expr V → Expr V
  | .arg v => p v
  | .ground => .ground
  | .arr a b => .arr (fill p a) (fill p b)
  | .call v f => .call v (fun x => fill p (f x))

def act (s : V → Expr V) : Expr V → Expr V
  | .arg v => .arg v
  | .ground => .ground
  | .arr a b => .arr (act s a) (act s b)
  | .call v f => fill (fun x => act s (f x)) (s v)

def Uses (P : V → Prop) : Expr V → Prop
  | .arg _ | .ground => True
  | .arr a b => Uses P a ∧ Uses P b
  | .call v f => P v ∧ ∀ x, Uses P (f x)

def keep (v : V) := call v arg

variable {s : V → Expr V}

theorem actCall {v : V} (f : V → Expr V) (h : s v = keep v) :
    act s (call v f) = call v (fun x => act s (f x)) := by
  rw [act,h,keep,fill]
  rfl

end Expr
end TLCA12.Offset.Pattern
