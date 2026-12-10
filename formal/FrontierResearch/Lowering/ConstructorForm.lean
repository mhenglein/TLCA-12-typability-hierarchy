import FrontierResearch.Lowering.BinderMaps
import FrontierResearch.Lowering.SimultaneousInputs
import FrontierResearch.Problem5.F1.Q010

/-! A single instantiation of a quantified operator determines both the
input and the result of the raw application in Church numeral one. -/
namespace FrontierResearch.Lowering.ConstructorForm

open Problem5 Problem5.Omega FiniteClients OpenObservations DomainHeads BinderMaps

/-- The operator is polymorphic. The same list of arguments selects its
domain and its codomain. -/
def body (ks : List Kind) (domain result : Ty) (values : List Ty) : Ty :=
  .arr (quantify ks (.arr domain result))
    (.arr (domain.subst (prefixSub values)) (result.subst (prefixSub values)))

theorem body_sub (ks : List Kind) (domain result : Ty) (vs : List Ty)
    (len : vs.length = ks.length) (s : Nat → Ty) :
    (body ks domain result vs).subst s =
      body ks (domain.subst (liftSubN ks.length s)) (result.subst (liftSubN ks.length s))
        (vs.map (fun x => x.subst s)) := by
  simp only [body, Ty.subst, IdentityDomain.quantify_subst, subst_prefix, len]

theorem build (kd : HasKind (ks ++ d) domain .star) (kr : HasKind (ks ++ d) result .star)
    (values : Arguments d ks vs) :
    HasType d g (F1.Q010.numeral 1) (body ks domain result vs) := by
  have kf := quant_omega (HasKind.arr kd kr)
  have kx := LocalKinding.kind_subst kd (SimultaneousInputs.valid values)
  have f := HasType.var (i := 1) (g := domain.subst (prefixSub vs) :: quantify ks (.arr domain result) :: g)
    rfl kf
  have op := values.apply (b := .arr domain result) f
  exact .lam kf (.lam kx (.app op (.var rfl kx)))

end FrontierResearch.Lowering.ConstructorForm
