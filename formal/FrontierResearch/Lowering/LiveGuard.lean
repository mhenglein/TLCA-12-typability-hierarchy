import FrontierResearch.Lowering.LiveBound

/-! The two-argument boundary for the projection itself. No limitation
on the number of uses, their positions or the discarded arguments. -/
namespace FrontierResearch.Lowering.LiveGuard

open Problem5 Problem5.Omega SingleRedex FixedOperator FixedResultReduction
open ObserverVariable (K W)
open LiveBound
open LiveCollapse (D Collapse)
open NonErasingControl (nonErasing)
open NormalSpine (ProperCtx)

private theorem kw : F1.HasKind d W .star :=
  F1.Boundary.typing_is_proper (IdentityOperator.k_first d [])

/-- Keep the result and the shared input, including nested uses of r. -/
theorem two (src : HasType [] [] (.lam m) D) (nf : redexes m = 0)
    (cap : count 0 0 m ≤ 2) : F1.HasType [] [] (.lam m) D := by
  have k : HasKind [] W .star := F1.Embedding.hasKind_embed kw
  have h := IdentityLookup.body_at_arrow src (by simp) k k
  have fit : Fits [] [W] [W] m := by
    intro i t look
    cases i with
    | zero => cases look; exact ⟨_,rfl,.project .refl cap⟩
    | succ i => simp at look
  exact .lam kw (projection (wfCons k (by simp [ProperCtx])) fit nf h)

/-- All guards used in the source reduction consume at most three arguments. -/
theorem budget (m : Term) (r : Nat) (ren : Nat → Nat) : count r 0 (ProjectionGuard.guard r ren m) ≤ 3 := by
  induction m generalizing r ren with
  | var i => simp [ProjectionGuard.guard,count]
  | lam b ih =>
    simp [ProjectionGuard.guard,count,ih,Nat.max_le]
  | app f u ihf ihu =>
    simp [ProjectionGuard.guard,count,Term.identity,ihf,ihu]

/-- A single wrapper application guarantees the maximum is attained. -/
theorem maximum (u : Term) : count 0 0 (ProjectionGuard.guard 0 Nat.succ (wrap u)) = 3 := by
  apply Nat.le_antisymm (budget _ _ _)
  simp only [wrap,ProjectionGuard.guard,count,if_true]
  exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    (Nat.le_max_left _ _)

def AtThree (m : Term) : Prop :=
  redexes m = 0 ∧ nonErasing (.lam m) = true ∧ count 0 0 m = 3 ∧ HasType [] [] (.lam m) D

theorem guarded (h : HasType [] [] u a) : AtThree (ProjectionGuard.guard 0 Nat.succ (wrap u)) := by
  obtain ⟨_,nf,uses,src⟩ := canonical_source h
  exact ⟨nf,uses,maximum _,src⟩

/-- For arbitrary operators meeting this bound, some typing of the
application suffices and is necessary. -/
theorem collapse_iff : Collapse ↔ ∀ m, AtThree m → F1.Typable (.app (.lam m) K) := by
  constructor
  · intro all m ok
    exact all _ ⟨[],[],W,by simp,.app ok.2.2.2 ObserverVariable.K_W⟩
  · intro test m hm
    obtain ⟨n,a,h⟩ := close_open hm
    have call := test _ (guarded h)
    exact extract_open (n := n) (ProjectionGuard.closedTest_first_reflect call)

/-- Exact operator retyping on the whole class is sufficient.
For the converse C053 only gives exact retyping on the canonical family. -/
theorem of_exact (exactOp : ∀ m, AtThree m → F1.HasType [] [] (.lam m) D) : Collapse := by
  apply collapse_iff_canonical.mpr
  intro u a h
  exact exactOp _ (guarded h)

end FrontierResearch.Lowering.LiveGuard
