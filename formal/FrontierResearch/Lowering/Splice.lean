import FrontierResearch.Lowering.OneUseSpine

/-! One saturated use of the first projection under the two result lambdas. -/
namespace FrontierResearch.Lowering.Splice

open Problem5 Problem5.Omega SingleRedex ObserverVariable

abbrev D : List Kind := [.star, .star]
abbrev X := Ty.var 1
abbrev Y := Ty.var 0
abbrev G : List Ty := [Y, X]

/-- Apply the arguments from left to right. -/
def apps (f : Term) (vs : List Term) : Term := vs.foldl Term.app f

/-- The free indices 0 and 1 denote y and x before and after adding r
at index 2. Nested binders are included in the width calculation. -/
def Scoped (s t : Term) (vs : List Term) : Prop :=
  freeWidth s ≤ 2 ∧ freeWidth t ≤ 2 ∧ ∀ v ∈ vs, freeWidth v ≤ 2

def operator (s t : Term) (vs : List Term) : Term :=
  .lam (.lam (.lam (apps (.app (.app (.var 2) s) t) vs)))

end FrontierResearch.Lowering.Splice
