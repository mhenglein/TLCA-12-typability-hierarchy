import FrontierResearch.Lowering.LocalClasses
import FrontierResearch.Lowering.GrowingObservations

/-! An arbitrary finite chain of new high binders. Each step uses the previous
term as a function and passes an identity at the next scheme. The constructor
argument changes from Gₙ to Gₙ₊₁. -/
namespace FrontierResearch.Lowering.LocalGrowth

open Problem5 Problem5.Omega LocalKinding LocalProjection LocalTrace LocalClasses OmegaTrace
open GrowingObservations

private abbrev atom (n : Nat) : Ty := .app (.var 0) (input n)
private abbrev s (n : Nat) : Ty := scheme (input n)
private abbrev pattern : Shared.Pattern := .arr .hole .hole

private theorem ak (n : Nat) : HasKind [Rigid.high] (atom n) .star := .app (.var rfl) (input_kind n)
private theorem sk (n : Nat) : HasKind [] (s n) .star := .all (.arr (ak n) (ak n))

private def identityAt (n : Nat) : Trace [] [] Term.identity (s n) :=
  .gen (.lam (ak n) (.var rfl (ak n)))

private theorem after_inst (n : Nat) :
    Conv (instantiate (.arr (atom n) (atom n)) transform) (.arr (s (n+1)) (s (n+1))) := by
  simpa only [instantiate, Ty.subst, Shared.closed_omega_sub (input_kind (d := []) n)]
    using Conv.arr (next_output n) (next_output n)

private def advance (n : Nat) (t : Trace [] [] m (s n)) :
    Trace [] [] (.app m Term.identity) (s (n+1)) :=
  .app (.conv (.inst t transform_kind) (after_inst n) (.arr (sk _) (sk _))) (identityAt _)

def subject : Nat → Term
  | 0 => Term.identity
  | k+1 => .app (subject k) Term.identity

def chain (n : Nat) : (k : Nat) → Trace [] [] (subject k) (s (n+k))
  | 0 => identityAt n
  | k+1 => advance (n+k) (chain n k)

/-- The raw proof, including every application, meets the source-only class
at every length and from every starting Gₙ. -/
theorem chain_covered (n k : Nat) : covered (chain n k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    exact ⟨⟨ih, .uniform pattern (input_kind (n+k)) .refl⟩, trivial⟩

theorem source_obstruction_passes : accepts GrowingObservations.trace = true := by
  apply covered_accepts
  exact ⟨trivial, .uniform pattern (input_kind 0) .refl⟩

private theorem projected_scheme (n : Nat) : project (sk n) = Rigid.unitTy := by
  change project (HasKind.all (HasKind.arr (ak n) (ak n))) = _
  rw [project_all (HasKind.arr (ak n) (ak n)), project_arr (ak n) (ak n), project_head (input_kind n)]
  rfl

theorem chain_lowers (n k : Nat) :
    HasType [] [] (subject k) (scheme (input (n+k))) ∧
    F1.HasType [] [] (subject k) Rigid.unitTy := by
  have target := lower (chain n k) (covered_accepts _ (chain_covered n k)) Env.nil
  rw [projected_scheme (n+k)] at target
  exact ⟨(chain n k).typing, target⟩

end FrontierResearch.Lowering.LocalGrowth
