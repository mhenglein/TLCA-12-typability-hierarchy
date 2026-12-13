import TLCA12.WalkNormalSub

/-! A projection of an input variable is neutral: replacing
a variable by such a projection cannot introduce a redex. -/
namespace TLCA12.Offset.Fold.Walk
open FomegaCollapse

def Neutral (t : Tm) := t.Normal ∧ ∀ b, t ≠ .lam b

private theorem normRen (x : Tm) (ρ : Nat → Nat) (hx : x.Normal) :
    (x.ren ρ).Normal := by
  induction x generalizing ρ with
  | var => trivial
  | lam _ ih => exact ih _ hx
  | ap f x ih jh =>
    obtain ⟨l,r,ne⟩ := hx
    refine ⟨ih _ l,jh _ r,?_⟩
    cases f with
    | lam => exact False.elim (ne _ rfl)
    | var | ap => simp [Tm.ren]

theorem Neutral.rename {x : Tm} (h : Neutral x) (ρ : Nat → Nat) :
    Neutral (x.ren ρ) := by
  refine ⟨normRen _ _ h.1,?_⟩
  cases x with
  | lam => exact False.elim (h.2 _ rfl)
  | var | ap => simp [Tm.ren]

theorem replace (x : Tm) (σ : Nat → Tm) (h : x.Normal) (ok : ∀ i, Neutral (σ i)) :
    (x.sub σ).Normal := by
  induction x generalizing σ with
  | var i => exact (ok i).1
  | lam x ih =>
    apply ih (Tm.lift σ) h
    intro i
    cases i with
    | zero => exact ⟨trivial,by simp [Tm.lift]⟩
    | succ i => exact (ok i).rename _
  | ap f x ih jh =>
    obtain ⟨l,r,ne⟩ := h
    refine ⟨ih _ l ok,jh _ r ok,?_⟩
    cases f with
    | var i => exact (ok i).2
    | lam => exact False.elim (ne _ rfl)
    | ap => simp [Tm.sub]

theorem project_neutral (j : Nat) (t : Tm) (h : Neutral t) : Neutral (project j t) := by
  induction j generalizing t with
  | zero => exact ⟨⟨h.1,trivial,h.2⟩,by simp [project,left]⟩
  | succ j ih =>
    exact ih (right t) ⟨⟨h.1,trivial,h.2⟩,by simp [right]⟩

theorem plug_normal {m : Tm} (normal : m.Normal) (j i : Nat) :
    (plug m (project j (.var i))).Normal :=
  replace m _ normal (fun _ => project_neutral j _ ⟨trivial,by simp⟩)

end TLCA12.Offset.Fold.Walk
