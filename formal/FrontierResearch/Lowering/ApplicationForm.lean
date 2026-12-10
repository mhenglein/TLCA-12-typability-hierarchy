import FrontierResearch.Lowering.BinderMaps
import FrontierResearch.Lowering.SimultaneousInputs
import FrontierResearch.Problem5.F1.Q010

/-! Types for λf.λx.f x in which x is instantiated before the application
and the value returned by f is instantiated afterwards. -/
namespace FrontierResearch.Lowering.ApplicationForm

open Problem5 Problem5.Omega OpenObservations DomainHeads FiniteClients BinderMaps

/-- f accepts an instance of x's declared type. The result of f x has its
own quantifiers, which are instantiated independently. -/
def body (xs zs : List Kind) (b c : Ty) (vs ws : List Ty) : Ty :=
  .arr (.arr (b.subst (prefixSub vs)) (quantify zs c))
    (.arr (quantify xs b) (c.subst (prefixSub ws)))

theorem body_sub (xs zs : List Kind) (b c : Ty) (vs ws : List Ty)
    (lv : vs.length = xs.length) (lw : ws.length = zs.length) (s : Nat → Ty) :
    (body xs zs b c vs ws).subst s =
      body xs zs (b.subst (liftSubN xs.length s)) (c.subst (liftSubN zs.length s))
        (vs.map (fun v => v.subst s)) (ws.map (fun w => w.subst s)) := by
  simp only [body, Ty.subst, IdentityDomain.quantify_subst, subst_prefix, lv, lw]

/-- These are actual types of the unannotated Church numeral one at any
constructor orders, including when both instantiation lists are nonempty. -/
theorem build (kb : HasKind (xs ++ d) b .star) (kc : HasKind (zs ++ d) c .star)
    (input : Arguments d xs vs) (output : Arguments d zs ws) :
    HasType d g (F1.Q010.numeral 1) (body xs zs b c vs ws) := by
  have kx := quant_omega kb
  have kf := HasKind.arr (LocalKinding.kind_subst kb (SimultaneousInputs.valid input)) (quant_omega kc)
  apply HasType.lam kf
  apply HasType.lam kx
  exact output.apply (.app (.var (i := 1) rfl kf) (input.apply (.var (i := 0) rfl kx)))

end FrontierResearch.Lowering.ApplicationForm
