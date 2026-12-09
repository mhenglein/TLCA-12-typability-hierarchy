import FrontierResearch.Lowering.ProofAlgebra
import FrontierResearch.Lowering.TreeStates

/-! An arrow tree runs on the tags in the algebra interpreting a source
typing. Constructor β-reduction applies a unary function to the common seed. -/
namespace FrontierResearch.Lowering.TreeInterpretation

open Problem5 Problem5.Omega MonomorphicObservation ProofAlgebra

/-- The arrow part of a representation acts as the node transition at every
depth of a well-formed input tree. -/
theorem fold_carries {σ : Type} (a : Algebra) {leaf : σ} {join : σ → σ → σ}
    (carries : Ty → σ → Prop) (seed_ok : carries seed leaf)
    (combine : ∀ {x y i j}, carries x i → carries y j →
      carries (.app (.app a.arrow x) y) (join i j))
    (ht : ArrowTree t) :
    carries (instantiate (tr a t) seed) (TreeStates.fold leaf join t) := by
  induction ht with
  | var => exact seed_ok
  | arr l r il ir =>
    have h := combine il ir
    simpa only [tr, instantiate, Ty.subst, Shared.closed_omega_sub a.arrow_kind, TreeStates.fold] using h

/-- Inputs may have constructor redexes. The only conversion premise
concerns the translated input and the translated normal tree. -/
theorem run_carries {σ : Type} (a : Algebra) {leaf : σ} {join : σ → σ → σ}
    (carries : Ty → σ → Prop) (seed_ok : carries seed leaf)
    (combine : ∀ {x y i j}, carries x i → carries y j →
      carries (.app (.app a.arrow x) y) (join i j))
    (respect : ∀ {x y i}, Conv x y → carries y i → carries x i)
    (ht : ArrowTree t) (hg : Conv f (tr a (.abs .star t))) :
    carries (.app f seed) (TreeStates.fold leaf join t) :=
  respect ((Conv.app hg .refl).trans .beta) (fold_carries a carries seed_ok combine ht)

end FrontierResearch.Lowering.TreeInterpretation
