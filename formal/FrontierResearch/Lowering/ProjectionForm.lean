import FrontierResearch.Lowering.BinderMaps

/-! The first projection retains its first argument across two arrows.
Middle kind binders can occur between them and can scope the discarded domain. -/
namespace FrontierResearch.Lowering.ProjectionForm

open Problem5.Omega FiniteClients OpenObservations BinderMaps

/-- In the final result, the fresh result binders are nearest, followed by
the middle binders. The retained argument is instantiated in that context. -/
def body (as ms rs : List Kind) (b e : Ty) (vs : List Ty) : Ty :=
  .arr (quantify as b)
    (quantify ms (.arr e (quantify rs ((shiftPast as (rs ++ ms) b).subst (prefixSub vs)))))

end FrontierResearch.Lowering.ProjectionForm
