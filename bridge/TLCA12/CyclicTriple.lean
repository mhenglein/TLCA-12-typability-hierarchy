import TLCA12.Dual

/-! A second projection gives a seed independently of any dependencies
of the first. A third component checks the conflict without introducing a redex.
Both projections ignore it. All local proof terms are in System F. -/
namespace TLCA12.Offset.Cyclic
open FomegaCollapse Dual Rejoin

variable {K L : List Kind} {A B R : Con K .star} {Γ : OCtx K} {x y : Tm} {n : Nat}

def tripleTy (A B : Con K .star) : Con K .star :=
  .all .star (.arr
    (.arr (A.ren KRen.wk) (.arr (B.ren KRen.wk) (.arr (Fan.name _) (.var .top)))) (.var .top))

theorem prodSub (A B : Con K .star) (s : KSub K L) :
    (tripleTy A B).sub s = tripleTy (A.sub s) (B.sub s) := by
  simp only [tripleTy,Con.sub,Con.sub_wk]
  rfl

theorem prodFits (ha : A.Fits 0) (hb : B.Fits 0) : (tripleTy A B).Fits 0 :=
  ⟨Nat.le_refl _,⟨ha.ren _,hb.ren _,Fan.good _ _,Nat.le_refl _⟩,Nat.le_refl _⟩

def triple (x y z : Tm) := Tm.lam
  (.ap (.ap (.ap (.var 0) (x.ren Nat.succ)) (y.ren Nat.succ)) (z.ren Nat.succ))

def left (x : Tm) := Tm.ap x (.lam (.lam (.lam (.var 2))))

def right (x : Tm) := Tm.ap x (.lam (.lam (.lam (.var 1))))

theorem tripleType {z : Tm} (hx : Ranked 0 Γ x A) (hy : Ranked 0 Γ y B)
    (hz : Ranked 0 Γ z (Fan.name K)) :
    Ranked 0 Γ (triple x y z) (tripleTy A B) := by
  have hf := prodFits hx.fits hy.fits
  refine .gen (.lam (.ap (.ap (.ap (.var rfl hf.2.1) ?_) ?_) ?_) hf.2.1) (Nat.le_refl _)
  · exact (hx.ren KRen.wk).rename Nat.succ (by intros; assumption)
  · exact (hy.ren KRen.wk).rename Nat.succ (by intros; assumption)
  · exact (hz.ren KRen.wk).rename Nat.succ (by intros; assumption)

private theorem selectType (h : Ranked 0 Γ x (tripleTy A B)) (hr : R.Fits 0) :
    Ranked 0 Γ x (.arr (.arr A (.arr B (.arr (Fan.name K) R))) R) := by
  have j := Ranked.inst R h hr
  change Ranked 0 Γ x (.arr (.arr ((A.ren KRen.wk).openAt R)
    (.arr ((B.ren KRen.wk).openAt R) (.arr (Fan.name K) R))) R) at j
  simpa only [Con.open_wk] using j

theorem leftType (ha : A.Fits 0) (hb : B.Fits 0) (h : Ranked 0 Γ x (tripleTy A B)) :
    Ranked 0 Γ (left x) A :=
  .ap (selectType h ha) (.lam (.lam (.lam (.var rfl ha) (Fan.good _ _)) hb) ha)

theorem rightType (ha : A.Fits 0) (hb : B.Fits 0) (h : Ranked 0 Γ x (tripleTy A B)) :
    Ranked 0 Γ (right x) B :=
  .ap (selectType h hb) (.lam (.lam (.lam (.var rfl hb) (Fan.good _ _)) hb) ha)

private theorem renNormal (m : Tm) (h : m.Normal) (ρ : Nat → Nat) : (m.ren ρ).Normal := by
  induction m generalizing ρ with
  | var => trivial
  | lam t ih => exact ih h (Tm.up ρ)
  | ap f x ih jh =>
    refine ⟨ih h.1 ρ,jh h.2.1 ρ,?_⟩
    cases f with
    | lam t => exact False.elim (h.2.2 t rfl)
    | var | ap => simp [Tm.ren]

theorem tripleNormal {z : Tm} (hx : x.Normal) (hy : y.Normal) (hz : z.Normal) :
    (triple x y z).Normal := by
  simp only [triple,Tm.Normal,renNormal x hx,renNormal y hy,renNormal z hz]
  simp

private theorem slide (x : Tm) (σ : Nat → Tm) (ρ : Nat → Nat) :
    (x.sub σ).ren ρ = x.sub (fun i => (σ i).ren ρ) := by
  induction x generalizing σ ρ with
  | var => rfl
  | ap f a ih jh => simp only [Tm.sub,Tm.ren,ih,jh]
  | lam x ih =>
    simp only [Tm.sub,Tm.ren,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [Tm.lift,Tm.ren_ren]; rfl

private theorem up (x : Tm) (σ : Nat → Tm) :
    (x.ren Nat.succ).sub (Tm.lift σ) = (x.sub σ).ren Nat.succ := by
  rw [Tm.sub_ren,slide]
  rfl

theorem tripleCut (x y z : Tm) (σ : Nat → Tm) :
    (triple x y z).sub σ = triple (x.sub σ) (y.sub σ) (z.sub σ) := by
  simp only [triple,Tm.sub,up]
  rfl

private theorem choose (x y : Tm) : Steps (.ap (.lam (x.ren Nat.succ)) y) x := by
  simpa only [Tm.sub_wk] using Steps.beta y (x.ren Nat.succ)

theorem leftSteps (x y z : Tm) : Steps (left (triple x y z)) x := by
  have one : Steps (left (triple x y z))
      (.ap (.ap (.ap (.lam (.lam (.lam (.var 2)))) x) y) z) := by
    simpa only [Tm.sub,Tm.sub_wk,Tm.first,triple,left] using
      Steps.beta (.lam (.lam (.lam (.var 2))))
        (.ap (.ap (.ap (.var 0) (x.ren Nat.succ)) (y.ren Nat.succ)) (z.ren Nat.succ))
  have two : Steps (.ap (.ap (.lam (.lam (.lam (.var 2)))) x) y)
      (.lam (x.ren Nat.succ)) := by
    apply (Steps.ap (Steps.beta x (.lam (.lam (.var 2)))) (.refl y)).trans
    have bind : Steps (.ap (.lam (.lam ((x.ren Nat.succ).ren Nat.succ))) y)
        (.lam (x.ren Nat.succ)) := by
      simpa only [Tm.sub,up,Tm.sub_wk] using
        Steps.beta y (.lam ((x.ren Nat.succ).ren Nat.succ))
    exact bind
  exact one.trans ((Steps.ap two (.refl z)).trans (choose x z))

theorem rightSteps (x y z : Tm) : Steps (right (triple x y z)) y := by
  have one : Steps (right (triple x y z))
      (.ap (.ap (.ap (.lam (.lam (.lam (.var 1)))) x) y) z) := by
    simpa only [Tm.sub,Tm.sub_wk,Tm.first,triple,right] using
      Steps.beta (.lam (.lam (.lam (.var 1))))
        (.ap (.ap (.ap (.var 0) (x.ren Nat.succ)) (y.ren Nat.succ)) (z.ren Nat.succ))
  have two : Steps (.ap (.ap (.lam (.lam (.lam (.var 1)))) x) y)
      (.lam (y.ren Nat.succ)) :=
    (Steps.ap (Steps.beta x (.lam (.lam (.var 1)))) (.refl y)).trans
      (Steps.beta y (.lam (.var 1)))
  exact one.trans ((Steps.ap two (.refl z)).trans (choose y z))

/-- This only asks to type the third field in some context. In particular
the type of the triple need not be a product, even up to conversion. -/
theorem lastField {z : Tm} {r : Nat} (h : Ranked r Γ (triple x y z) A) :
    ∃ (L : List Kind) (Δ : OCtx L) (C : Con L .star), Ranked r Δ z C := by
  generalize eq : triple x y z = w at h
  induction h with
  | var | ap => contradiction
  | inst _ _ _ ih | gen _ _ ih | conv _ _ _ ih => exact ih eq
  | @lam V Γ t _ _ body _ =>
    cases eq
    obtain ⟨B,_,_,arg⟩ := body.inv_ap
    exact ⟨V,Γ,B,Ranked.unrename Nat.succ arg (by intros; assumption)⟩

end TLCA12.Offset.Cyclic
