import FrontierResearch.Lowering.ComputedInstances
/-! The two copies of the computed subject `I I` start with the same higher-order
scheme. The function copy instantiates it at the constant returning `U → U`.
The argument copy uses the constant returning `U`. Both replacement proofs
work in the empty context. -/
namespace FrontierResearch.Lowering.ComputedInstanceControls
open Problem5 Problem5.Omega
open OmegaTrace IdentitySchemes LocalReduction
private abbrev U := Rigid.unitTy
private abbrev P := AnchoredConsumer.p
private abbrev I := Term.identity
private abbrev unaryIdentity := AnchoredConsumer.inputTy
private abbrev schemeBody : Ty := .arr (.app (.var 0) unaryIdentity) (.app (.var 0) unaryIdentity)
private abbrev unitKind (d : List Kind) : HasKind d U .star := .all (.arr (.var rfl) (.var rfl))
private abbrev unaryArg : HasKind [Rigid.high] unaryIdentity Rigid.unary := .abs (.var rfl)
private abbrev schemeKind : HasKind [] P .star :=
  .all (.arr (.app (.var rfl) unaryArg) (.app (.var rfl) unaryArg))
private abbrev A : Ty := .arr U U

private abbrev payload : Bool → Ty | true => A | false => U
private abbrev constructorArg (b : Bool) : Ty := .abs Rigid.unary (payload b)
private theorem payloadKind (d : List Kind) (b : Bool) : HasKind d (payload b) .star := by
  cases b
  exact unitKind _
  exact .arr (unitKind _) (unitKind _)
private abbrev constructorKind (b : Bool) : HasKind [] (constructorArg b) Rigid.high := .abs (payloadKind _ b)
private abbrev computed := Term.app I I

private def identityU : Trace [] [] I U := .gen (.lam (.var rfl) (.var rfl (.var rfl)))
private def highSource : Trace [] [] computed P := by
  let identityAtScheme : Trace [] [] I P :=
    .gen (.lam (.app (.var rfl) unaryArg) (.var rfl (.app (.var rfl) unaryArg)))
  exact .app (.inst identityU schemeKind) identityAtScheme
private def instantiated (b : Bool) : Trace [] [] computed (instantiate schemeBody (constructorArg b)) := .inst highSource (constructorKind b)
private theorem toArrow (b : Bool) : Conv (instantiate schemeBody (constructorArg b)) (.arr (payload b) (payload b)) := by
  cases b <;> exact .arr .beta .beta
private theorem targetKind (b : Bool) : HasKind [] (instantiate schemeBody (constructorArg b)) .star :=
  LocalKinding.proper (instantiated b).typing
private theorem accept (b : Bool) : accepts (targetKind b) = true := by
  apply (accepts_iff_lookup (g := [U]) (i := 0) (targetKind b) rfl).mpr
  have atU : HasType [] [U] (.var 0) U := .var rfl (unitKind _)
  have atArrow : HasType [] [U] (.var 0) (.arr (payload b) (payload b)) := by
    cases b
    · exact .inst atU (unitKind [])
    · exact .inst atU (show HasKind [] A .star from .arr (unitKind []) (unitKind []))
  exact .conv atArrow (toArrow b).sym (targetKind b)

private def converted (b : Bool) : Trace [] [] computed (.arr (payload b) (payload b)) :=
  .conv (instantiated b) (toArrow b) (.arr (payloadKind _ b) (payloadKind _ b))

/-- Its two children each use one high instantiation at an application. -/
def source : Trace [] [] (.app computed computed) A := .app (converted true) (converted false)

private theorem admissibleSide (b : Bool) :
    ComputedInstances.ComputedAdmissible (out := []) (converted b) := by
  exact .conv _ _ (.of_identityTree (constructorKind b) (by decide) (targetKind b) (accept b) rfl)

/-- The constructor arguments at the high instantiation nodes, from left to right. -/
def highArguments : Trace d g m a → List Ty
  | .var _ _ => []
  | .lam _ t | .gen t | .conv t _ _ => highArguments t
  | .app f x => highArguments f ++ highArguments x
  | @Trace.inst _ _ _ k _ b t _ =>
    highArguments t ++ (if F1.firstKind k then [] else [b])

theorem two_distinct_constructors :
    highArguments source = [.abs Rigid.unary (.arr U U), .abs Rigid.unary U] ∧
    (.abs Rigid.unary (.arr U U) : Ty) ≠ .abs Rigid.unary U := by decide

/-- Replay the complete source trace at the same result in the empty context. -/
theorem exact_replay : ∃ result : Trace [] [] (.app computed computed) A,
    firstOnly result = true := by
  apply ComputedInstances.replay_trace source (.app (admissibleSide true) (admissibleSide false))
  intro i t look
  simp at look

/-- Two distinct open leaves and a literal identity all use the same ordinary
rule. Removing the second declaration makes that raw tree fail the test. -/
theorem mixed_tree_control :
    let m := Term.app (.var 1) (.app I (.var 0))
    ComputedInstances.identityTree [U, U] m = true ∧
    ComputedInstances.identityTree [U] m = false := by decide

/-- The lookup test is sufficient at computed subjects. A closed identity
tree can also have an exact asymmetric type that the lookup test rejects. -/
theorem asymmetric_tree :
    F1.HasType [] [] computed (.arr U A) ∧
    accepts (show HasKind [] (.arr U A) .star from .arr (unitKind []) (payloadKind [] true)) = false := by
  constructor
  · apply (ComputedInstances.closedTree_iff_identity_f1 (.app .identity .identity) _).mpr
    have ku : F1.HasKind [] U .star := .all (.arr (.var rfl) (.var rfl))
    have x : F1.HasType [] [U] (.var 0) U := .var rfl ku
    exact .lam ku (.inst x ku)
  · exact rejects_asymmetric _

end FrontierResearch.Lowering.ComputedInstanceControls
