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

/-- Lift below the result variables and the middle variables in sequence. -/
theorem lift_join (rs ms : List Kind) (s : Nat → Ty) :
    liftSubN rs.length (liftSubN ms.length s) = liftSubN (rs ++ ms).length s := by
  induction rs with
  | nil => rfl
  | cons q rs ih => exact congrArg liftSub ih

/-- Substituting for the outer variables leaves all three local prefixes in
place. The discarded argument sees only the middle variables. -/
theorem body_sub (as ms rs : List Kind) (b e : Ty) (vs : List Ty) (len : vs.length = as.length)
    (s : Nat → Ty) :
    (body as ms rs b e vs).subst s =
      body as ms rs (b.subst (liftSubN as.length s)) (e.subst (liftSubN ms.length s))
        (vs.map (fun x => x.subst (liftSubN (rs ++ ms).length s))) := by
  unfold body
  simp only [Ty.subst, IdentityDomain.quantify_subst]
  rw [lift_join rs ms, subst_prefix, len, shift_subst]

end FrontierResearch.Lowering.ProjectionForm
