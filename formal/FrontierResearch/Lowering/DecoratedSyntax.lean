import FrontierResearch.Lowering.LocalKinding

/-! Represent each proper type by a type-level pair. Term typing reads the
first field. Arrows and universals record a chosen proper type in the second. -/
namespace FrontierResearch.Lowering.Decorated

open Problem5 Problem5.Omega

abbrev selectorKind : Kind := .arr .star (.arr .star .star)
abbrev pairKind : Kind := .arr selectorKind .star

def liftKind : Kind → Kind
  | .star => pairKind
  | .arr k j => .arr (liftKind k) (liftKind j)

def pair (a b : Ty) : Ty :=
  .abs selectorKind (.app (.app (.var 0) (a.rename Nat.succ)) (b.rename Nat.succ))

def value (p : Ty) : Ty := .app p (.abs .star (.abs .star (.var 1)))
def tag (p : Ty) : Ty := .app p (.abs .star (.abs .star (.var 0)))

def tr (marker : Ty) : Ty → Ty
  | .var i => .var i
  | .app f a => .app (tr marker f) (tr marker a)
  | .abs k b => .abs (liftKind k) (tr (marker.rename Nat.succ) b)
  | .arr a b => pair (.arr (value (tr marker a)) (value (tr marker b))) marker
  | .all k b => pair (.all (liftKind k) (value (tr (marker.rename Nat.succ) b))) marker

end FrontierResearch.Lowering.Decorated
