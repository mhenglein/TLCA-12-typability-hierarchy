import FrontierResearch.Lowering.ComputedReplacement
import FrontierResearch.Lowering.ReplacementConsumerExample

/-! Distinguish a computed high call that forwards z linearly from one that
forwards z by first duplicating an identity function. Both have source types. -/
namespace FrontierResearch.Lowering.ComputedReplacementExample
open Problem5 Problem5.Omega OmegaTrace
open ReplacementConsumerExample

private abbrev u := Rigid.unitTy
private abbrev q := Representability.quantified
private abbrev witness := Ty.abs Rigid.unary q
private abbrev sourceBody := Ty.arr u (.arr (.app (.var 0) Conversion.identity) u)
private abbrev result := instantiate sourceBody witness
private theorem ko : HasKind (Rigid.high :: d) (.app (.var 0) Conversion.identity) .star := .app (.var rfl) (.abs (.var rfl))
private theorem kq : HasKind d q .star := .all (.arr ko ko)
private theorem ka : HasKind d original .star := ProducersSyntax.omega_closed (LocalKinding.proper supplies.2)

/-- Put the redex in an operand below another identity. -/
abbrev forwarded := Term.app Term.identity (.app Term.identity (.var 0))
def nested : Trace [] [original] forwarded result :=
  .inst (.app (.lam ka (.var rfl ka)) (.app (.lam ka (.var rfl ka)) (.var rfl ka))) (.abs kq)

/-- The outer variable uses f twice. Applying this function to I still
returns z by unrestricted beta reduction. Single-use reduction stops here. -/
abbrev duplicated := Term.app (.lam (.app (.var 0) (.app (.var 0) (.var 1)))) Term.identity
def nonlinear : Trace [] [original] duplicated result :=
  let k := HasKind.arr ka ka
  let f := Trace.var (g := [.arr original original, original]) (i := 0) rfl k
  let z := Trace.var (g := [.arr original original, original]) (i := 1) rfl ka
  .inst (.app (.lam k (.app f (.app f z))) (.lam ka (.var rfl ka))) (.abs kq)

theorem computed_checks :
    ReplacementConsumer.check ReplacementConsumer.headOnly computed = false ∧
    ComputedReplacement.check ReplacementConsumer.headOnly computed = true ∧
    ComputedReplacement.check ReplacementConsumer.headOnly nested = true ∧
    ComputedReplacement.check ReplacementConsumer.headOnly nonlinear = false := by
  have done (i : Nat) : SingleUseReduction.normalForm (.var i) = .var i := by
    rw [SingleUseReduction.normalForm_step]
    rfl
  have inner : SingleUseReduction.normalForm (.app Term.identity (.var 0)) = .var 0 := by
    rw [SingleUseReduction.normalForm_step]
    exact done 0
  have outer : SingleUseReduction.normalForm forwarded = .var 0 := by
    rw [SingleUseReduction.normalForm_step]
    exact inner
  have stuck : SingleUseReduction.normalForm duplicated = duplicated := by
    rw [SingleUseReduction.normalForm_step]
    rfl
  refine ⟨rfl,?_,?_,?_⟩
  · change (ComputedReplacement.site _ (.app Term.identity (.var 0)) || _) = true
    simp [ComputedReplacement.site,inner,ReplacementConsumer.headOnly]
  · change (ComputedReplacement.site _ forwarded || _) = true
    simp [ComputedReplacement.site,outer,ReplacementConsumer.headOnly]
  · change (ComputedReplacement.site _ duplicated || (false && _)) = false
    simp [ComputedReplacement.site,stuck,duplicated]

theorem nested_program :
    ExactLookup.Ordinary [] [] (.app (.lam forwarded) Term.kestrel) result ∧
    F1.Typable (.app (.lam forwarded) Term.kestrel) := by
  have h := ComputedReplacement.whole supplies.1 supplies.2 nested computed_checks.2.2.1 (by simp)
  exact ⟨h,(LocalReduction.typable_iff_ordinary_proof _).mpr ⟨[],[],result,by simp,h⟩⟩

/-- The rejected case has an unrestricted reduction to z. This witnesses
the boundary of the check on an inhabited source, independently of the test. -/
theorem duplicated_reduces : Subject.Steps duplicated (.var 0) := by
  apply Subject.Steps.cons (.beta _ _)
  apply Subject.Steps.cons (.beta _ _)
  exact .cons (.beta _ _) (.refl _)

end FrontierResearch.Lowering.ComputedReplacementExample
