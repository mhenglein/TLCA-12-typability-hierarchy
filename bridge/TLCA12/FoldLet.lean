import TLCA12.Offset

/-! Invert a let without losing the result type. If generalization
follows the application, generalize the intermediate declaration too.
The body can reopen it at the fresh parameter. -/
namespace TLCA12.Offset.Fold
open FomegaCollapse
variable {r : Nat} {K : List Kind} {Γ : OCtx K}
  {A : Con K .star} {m n : Tm}

private theorem reopen {j : Kind} {P : Con (j :: K) .star}
    (fit : P.Fits r) (hj : j.order ≤ r) :
    Ranked r ((OCtx.wk (.all j P :: Γ) j)) (.var 0) P := by
  have use : Ranked r (OCtx.wk (.all j P :: Γ) j) (.var 0)
      ((Con.all j P).ren KRen.wk) :=
    .var rfl (Con.Fits.ren (a := Con.all j P) ⟨hj,fit⟩ _)
  have step := Ranked.inst (.var .top) use hj
  have eq : (P.ren (KRen.lift KRen.wk j)).openAt (.var .top) = P := by
    rw [Con.openAt,Con.ren_sub]
    refine Eq.trans ?_ (Con.sub_id P)
    congr 1
    funext i x
    cases x <;> rfl
  change Ranked r _ _ ((P.ren (KRen.lift KRen.wk j)).openAt (.var .top)) at step
  rwa [eq] at step

theorem split (h : Ranked r Γ (.ap (.lam m) n) A) :
    ∃ P, Ranked r Γ n P ∧ Ranked r (P :: Γ) m A := by
  generalize eq : Tm.ap (.lam m) n = t at h
  induction h with
  | var | lam => contradiction
  | ap hf hx => cases eq; exact ⟨_,hx,hf.inv_lam⟩
  | inst b _ fit ih =>
    obtain ⟨P,x,body⟩ := ih eq
    exact ⟨P,x,.inst b body fit⟩
  | conv _ e fit ih =>
    obtain ⟨P,x,body⟩ := ih eq
    exact ⟨P,x,.conv body e fit⟩
  | @gen V Δ _ j B _ hj ih =>
    obtain ⟨P,x,body⟩ := ih eq
    refine ⟨.all j P,.gen x hj,.gen ?_ hj⟩
    rw [← Tm.sub_id m]
    apply body.cut
    intro i T hi fit
    cases i with
    | zero =>
      have e : P = T := by simpa using hi
      subst T
      exact reopen fit hj
    | succ i => exact .var hi fit

theorem let_iff :
    Ranked r Γ (.ap (.lam m) n) A ↔ ∃ P, Ranked r Γ n P ∧ Ranked r (P :: Γ) m A := by
  refine ⟨split,?_⟩
  rintro ⟨P,x,body⟩
  exact .ap (.lam body x.fits) x

end TLCA12.Offset.Fold
