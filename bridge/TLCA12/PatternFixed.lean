import TLCA12.PatternNames
import TLCA12.SpanTestSupport

/-! Stability of a compiled body under a substitution fixing its heads. -/
namespace TLCA12.Offset.Pattern
open FomegaCollapse Scheme SpanTest
variable {V : Type} {K W : List Kind} {i : Kind} {xs : List V}

variable {g h : V → Con K (arity xs .star)} {P : V → Prop} {a : Expr V}

theorem draw.depends (k : ∀ v, P v → g v = h v) (p : V → Ty K) (u : Expr.Uses P a) :
    draw xs g p a = draw xs h p a := by
  induction a with
  | arg _ | ground => rfl
  | arr a b l r => rw [draw,draw,l u.1,r u.2]
  | call v f ih =>
    rw [draw,draw,k _ u.1,funext (fun x => ih x (u.2 x))]

theorem code.fixed (s : KSub K K) (k : ∀ v, P v → (g v).sub s = g v) (u : Expr.Uses P a) :
    (code xs g a).sub s = code xs g a := by
  unfold code
  rw [lambdas.sub,draw.sub,funext (slot.keep s xs)]
  congr 1
  refine draw.depends (P := P) ?_ _ u
  intro v c
  have e : ((g v).ren (outer K (kinds xs))).sub (extend s (kinds xs)) =
      ((g v).sub s).ren (outer K (kinds xs)) := by
    rw [Con.ren_sub,Con.sub_ren]
    congr 1
    funext i z
    exact extend.outerVar _ _ _
  rw [e,k _ c]

namespace Rules
open Expr
variable (R : Rules V) (l : V → Nat)

theorem uses (b : Bool) (v : V) (h : R.sign v = b) :
    Uses (fun x => R.sign x = b) (R.action l b v) := by
  simp only [action,h,↓reduceIte]
  generalize R.rhs v = a
  induction a with
  | base => trivial
  | var v => exact R.single _ _ _
  | arr a c i j => exact ⟨i,j⟩

end Rules
end TLCA12.Offset.Pattern
