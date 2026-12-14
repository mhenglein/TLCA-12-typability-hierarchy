import TLCA12.PatternExpr

/-! Reconstruct a value at the other endpoint from the proper-type
values supplied at this endpoint. Only heads of one sign are needed. -/
namespace TLCA12.Offset.Pattern
variable {V X Y : Type}
namespace Rules
open Expr

variable (R : Rules V) (l : V → Nat)

def value (v : V) : Expr V :=
  .call v (fun w => if l w < l v then value w else .ground)
termination_by l v

def read (b : Bool) (v : V) : Expr V :=
  if R.sign v = b then .call v (fun w => if l w < l v then read b w else .ground)
  else (R.rhs v).fold ground arr arg
termination_by l v

def action (b : Bool) (v : V) : Expr V :=
  if R.sign v = b then (R.rhs v).fold ground arr (R.read l b)
  else keep v

theorem single (b : Bool) (v : V) : Uses (fun x => R.sign x = b) (R.read l b v) := by
  rw [read]
  split
  · rename_i e
    refine ⟨e,fun x => ?_⟩
    dsimp only
    split
    · exact single b x
    · trivial
  · generalize R.rhs v = a
    induction a with
    | var v | base => trivial
    | arr a c h k => exact ⟨h,k⟩
termination_by l v

end Rules
end TLCA12.Offset.Pattern
