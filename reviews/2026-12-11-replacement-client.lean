import FrontierResearch.Lowering.ReplacementConsumer
import FrontierResearch.Lowering.ReplacementConsumerExample

/-!
Independent review of the published replacement-consumer result.

The first client below has two marked positions. The second closes the same
two-position pattern under a lambda, which checks the layout transport.
The final examples replay the published high-intermediate client and its
computed-site rejection.
-/

namespace FrontierResearch.Lowering.ReviewReplacement

open Problem5 Problem5.Omega
open OmegaTrace ExactLookup ReplacementConsumer
open ReplacementConsumerExample

private abbrev u : Ty := Rigid.unitTy
private abbrev funTy : Ty := .arr u u

private theorem ku : HasKind [] u .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem kfun : HasKind [] funTy .star :=
  .arr ku ku

private theorem kuF : F1.HasKind [] u .star :=
  .all (.arr (.var rfl) (.var rfl))

private theorem kfunF : F1.HasKind [] funTy .star :=
  .arr kuF kuF

private theorem backU : HasType [] [u] (.var 0) u :=
  .var rfl ku

private theorem backFun : HasType [] [funTy] (.var 0) funTy :=
  .var rfl kfun

private def marksTwo : Nat -> Bool
  | 0 => true
  | 1 => true
  | _ => false

private theorem twoLayout : Layout marksTwo [funTy, u] [funTy, u] where
  marked i h := by
    cases i with
    | zero =>
        exact ⟨funTy, funTy, rfl, rfl, kfunF, backFun⟩
    | succ i =>
        cases i with
        | zero =>
            exact ⟨u, u, rfl, rfl, kuF, backU⟩
        | succ i =>
            cases h
  keep := by
    intro i a h look
    cases i with
    | zero => cases h
    | succ i =>
        cases i with
        | zero => cases h
        | succ i =>
            have impossible : i + 2 < 2 :=
              (List.getElem?_eq_some_iff.mp look).1
            omega

private def twoTrace :
    Trace [] [funTy, u] (.app (.var 0) (.var 1)) u :=
  .app (.var rfl kfun) (.var rfl ku)

private def bodyTrace :
    Trace [] [u, funTy, u] (.app (.var 1) (.var 2)) u :=
  .app (.var (i := 1) (a := funTy) (by rfl) kfun)
    (.var (i := 2) (a := u) (by rfl) ku)

private def closedTwoTrace :
    Trace [] [funTy, u] (.lam (.app (.var 1) (.var 2))) (.arr u u) :=
  .lam ku bodyTrace

/-- Both marked variable positions are replayed at their exact original type. -/
theorem two_marked_positions :
    ReplacementConsumer.check marksTwo twoTrace = true ∧
      Ordinary [] [funTy, u] (.app (.var 0) (.var 1)) u := by
  constructor
  · rfl
  · exact ReplacementConsumer.replay twoTrace rfl twoLayout

/-- The same two marked positions survive the binder shift used by replay. -/
theorem two_marked_positions_under_lambda :
    ReplacementConsumer.check marksTwo closedTwoTrace = true ∧
      Ordinary [] [funTy, u] (.lam (.app (.var 1) (.var 2))) (.arr u u) := by
  constructor
  · rfl
  · exact ReplacementConsumer.replay closedTwoTrace rfl twoLayout

/-- The published client contains two distinct higher-order arguments at one
shared marked source position, including the unrepresentable intermediate. -/
theorem published_high_intermediates :
    ComputedInstanceControls.highArguments client =
      [.abs Rigid.unary Representability.quantified,
       .abs Rigid.unary Rigid.unitTy] ∧
      (Ty.abs Rigid.unary Representability.quantified) ≠
        .abs Rigid.unary Rigid.unitTy :=
  high_arguments

/-- The computed application has no marked variable head and is rejected. -/
theorem published_computed_reject :
    ReplacementConsumer.check headOnly computed = false :=
  computed_rejected

end FrontierResearch.Lowering.ReviewReplacement
