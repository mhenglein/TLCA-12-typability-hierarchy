import TLCA12.WalkNormalApply

/-! Inversion and normality for a Church pair.

The result type of a pair is intentionally arbitrary.  The inversion
therefore follows the term through the typing rules rather than assuming a
pair-shaped result type.
-/
namespace TLCA12.Offset.Fold
open FomegaCollapse

variable {r : Nat} {K : List Kind} {Γ : OCtx K}

private theorem pair_normal_ren {t : Tm} (h : t.Normal) (ρ : Nat → Nat) :
    (t.ren ρ).Normal := by
  induction t generalizing ρ with
  | var => trivial
  | lam t ih => exact ih h (Tm.up ρ)
  | ap f x ih jh =>
    obtain ⟨hf,hx,e⟩ := h
    refine ⟨ih hf _,jh hx _,?_⟩
    cases f with
    | lam t => exact False.elim (e t rfl)
    | var | ap => simp [Tm.ren]

theorem pair_normal {x y : Tm} (hx : x.Normal) (hy : y.Normal) :
    (pair x y).Normal := by
  simp only [pair,Tm.Normal,pair_normal_ren hx _,pair_normal_ren hy _]
  simp

theorem pair_split {s t : Tm} {A : Con K .star}
    (d : Ranked r Γ (pair s t) A) :
    ∃ P Q, Ranked r Γ s P ∧ Ranked r Γ t Q ∧
      Ranked r [P,Q] (pair (.var 0) (.var 1)) A := by
  generalize eq : pair s t = v at d
  induction d with
  | var | ap => contradiction
  | @lam V Δ body a b h ha =>
    cases eq
    obtain ⟨P,Q,hs,ht,spine⟩ := pair_core h
    exact ⟨P,Q,hs,ht,.lam spine ha⟩
  | inst b hb fit ih =>
    obtain ⟨P,Q,hs,ht,h⟩ := ih eq
    exact ⟨P,Q,hs,ht,.inst b h fit⟩
  | conv h e fit ih =>
    obtain ⟨P,Q,hs,ht,hp⟩ := ih eq
    exact ⟨P,Q,hs,ht,.conv hp e fit⟩
  | @gen V Δ _ j B _ hj ih =>
    obtain ⟨P,Q,hs,ht,hp⟩ := ih eq
    exact ⟨.all j P,.all j Q,.gen hs hj,.gen ht hj,closeTwo hp hj⟩

end TLCA12.Offset.Fold
