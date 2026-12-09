import FrontierResearch.Lowering.LocalKinding

/-! A representation of each proper type. Its visible part must carry
function and universal types. It may store additional information. -/
namespace FrontierResearch.Lowering.ProofAlgebra

open Problem5 Problem5.Omega

structure Algebra where
  carrier : Kind
  view : Ty
  arrow : Ty
  box : Ty
  view_kind : HasKind [] view (.arr carrier .star)
  arrow_kind : HasKind [] arrow (.arr carrier (.arr carrier carrier))
  box_kind : HasKind [] box (.arr .star carrier)
  view_arrow (x y : Ty) :
    Conv (.app view (.app (.app arrow x) y)) (.arr (.app view x) (.app view y))
  view_box (x : Ty) : Conv (.app view (.app box x)) x

def lift (a : Algebra) : Kind → Kind
  | .star => a.carrier
  | .arr k j => .arr (lift a k) (lift a j)

def tr (a : Algebra) : Ty → Ty
  | .var i => .var i
  | .app f x => .app (tr a f) (tr a x)
  | .abs k b => .abs (lift a k) (tr a b)
  | .arr x y => .app (.app a.arrow (tr a x)) (tr a y)
  | .all k b => .app a.box (.all (lift a k) (.app a.view (tr a b)))

/-- The proper type assigned to an unchanged subject in the translated derivation. -/
def visible (a : Algebra) (t : Ty) : Ty := .app a.view (tr a t)

end FrontierResearch.Lowering.ProofAlgebra
