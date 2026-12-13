import TLCA12.FoldExpose

/-! Substituting the same neutral term for all occurrences of
a single input commutes with renaming, cut and reduction. -/
namespace TLCA12.Offset.Fold.Walk
open FomegaCollapse

def plug (t u : Tm) := t.sub (fun _ => u)

theorem renameSub (x : Tm) (σ : Nat → Tm) (ρ : Nat → Nat) :
    (x.sub σ).ren ρ = x.sub (fun i => (σ i).ren ρ) := by
  induction x generalizing σ ρ with
  | var => rfl
  | ap _ _ ih jh => simp only [Tm.sub,Tm.ren,ih,jh]
  | lam x ih =>
    simp only [Tm.sub,Tm.ren,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [Tm.lift,Tm.ren_ren]; rfl

theorem twice (x : Tm) (σ τ : Nat → Tm) :
    (x.sub σ).sub τ = x.sub (fun i => (σ i).sub τ) := by
  induction x generalizing σ τ with
  | var => rfl
  | ap _ _ ih jh => simp only [Tm.sub,ih,jh]
  | lam x ih =>
    simp only [Tm.sub,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [Tm.lift,Tm.sub_ren,renameSub]

theorem renameSteps {x y : Tm} (ρ : Nat → Nat) (h : Steps x y) :
    Steps (x.ren ρ) (y.ren ρ) := by
  induction h generalizing ρ with
  | refl => exact .refl _
  | trans _ _ ih jh => exact .trans (ih ρ) (jh ρ)
  | ap _ _ ih jh => exact .ap (ih ρ) (jh ρ)
  | lam _ ih => exact .lam (ih (Tm.up ρ))
  | beta x t =>
    have e : (t.sub (Tm.first x)).ren ρ =
        (t.ren (Tm.up ρ)).sub (Tm.first (x.ren ρ)) := by
      rw [renameSub,Tm.sub_ren]
      congr 1
      funext i
      cases i <;> rfl
    rw [e]
    exact .beta _ _

theorem reduction (x : Tm) {σ τ : Nat → Tm} (h : ∀ i, Steps (σ i) (τ i)) :
    Steps (x.sub σ) (x.sub τ) := by
  induction x generalizing σ τ with
  | var i => exact h i
  | ap _ _ ih jh => exact .ap (ih h) (jh h)
  | lam x ih =>
    apply Steps.lam
    apply ih
    intro i
    cases i with
    | zero => exact .refl _
    | succ i => exact renameSteps _ (h i)

variable {K : List Kind} {Γ : OCtx K} {r : Nat} {A P : Con K .star} {m : Tm}

theorem substAgree (h : Ranked r Γ m A) {σ τ : Nat → Tm}
    (agree : ∀ i, i < Γ.length → σ i = τ i) : m.sub σ = m.sub τ := by
  induction h generalizing σ τ with
  | var e _ =>
    apply agree
    apply Nat.lt_of_not_ge
    intro bad
    rw [List.getElem?_eq_none bad] at e
    contradiction
  | ap _ _ ih jh => simp only [Tm.sub,ih agree,jh agree]
  | lam _ _ ih =>
    apply congrArg Tm.lam
    apply ih
    intro i hi
    cases i with
    | zero => rfl
    | succ i => simp only [Tm.lift,agree i (by simpa using hi)]
  | gen _ _ ih => exact ih (fun i hi => agree i (by simpa [OCtx.wk] using hi))
  | inst _ _ _ ih | conv _ _ _ ih => exact ih agree

theorem unchanged (h : Ranked r [P] m A) : plug m (.var 0) = m := by
  apply Eq.trans _ (Tm.sub_id m)
  apply substAgree h
  intro i hi
  have e : i = 0 := by simp at hi; omega
  rw [e]

end TLCA12.Offset.Fold.Walk
