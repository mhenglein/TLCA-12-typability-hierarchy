import TLCA12.Dual

/-! A second projection gives a seed independently of any dependencies
of the first. The test in an erased argument leaves both projections
unchanged. All local proof terms are in System F. -/
namespace TLCA12.Offset.Cyclic
open FomegaCollapse Dual Rejoin

variable {K L : List Kind} {A B R : Con K .star} {Γ : OCtx K} {x y : Tm} {n : Nat}

def prod (A B : Con K .star) : Con K .star :=
  .all .star (.arr (.arr (A.ren KRen.wk) (.arr (B.ren KRen.wk) (.var .top))) (.var .top))

theorem prodSub (A B : Con K .star) (s : KSub K L) :
    (prod A B).sub s = prod (A.sub s) (B.sub s) := by
  simp only [prod,Con.sub,Con.sub_wk]
  rfl

theorem prodFits (ha : A.Fits 0) (hb : B.Fits 0) : (prod A B).Fits 0 :=
  ⟨Nat.le_refl _,⟨ha.ren _,hb.ren _,Nat.le_refl _⟩,Nat.le_refl _⟩

def pair (x y : Tm) := Tm.lam (.ap (.ap (.var 0) (x.ren Nat.succ)) (y.ren Nat.succ))

def left (x : Tm) := Tm.ap x (.lam (.lam (.var 1)))

def right (x : Tm) := Tm.ap x (.lam (.lam (.var 0)))

def test (x y : Tm) := Tm.ap (.lam (x.ren Nat.succ)) y

theorem pairType (hx : Ranked 0 Γ x A) (hy : Ranked 0 Γ y B) :
    Ranked 0 Γ (pair x y) (prod A B) := by
  have hf := prodFits hx.fits hy.fits
  refine .gen (.lam (.ap (.ap (.var rfl hf.2.1) ?_) ?_) hf.2.1) (Nat.le_refl _)
  · exact (hx.ren KRen.wk).rename Nat.succ (by intros; assumption)
  · exact (hy.ren KRen.wk).rename Nat.succ (by intros; assumption)

private theorem selectType (h : Ranked 0 Γ x (prod A B)) (hr : R.Fits 0) :
    Ranked 0 Γ x (.arr (.arr A (.arr B R)) R) := by
  have j := Ranked.inst R h hr
  change Ranked 0 Γ x (.arr (.arr ((A.ren KRen.wk).openAt R)
    (.arr ((B.ren KRen.wk).openAt R) R)) R) at j
  simpa only [Con.open_wk] using j

theorem leftType (ha : A.Fits 0) (hb : B.Fits 0) (h : Ranked 0 Γ x (prod A B)) :
    Ranked 0 Γ (left x) A :=
  .ap (selectType h ha) (.lam (.lam (.var rfl ha) hb) ha)

theorem rightType (ha : A.Fits 0) (hb : B.Fits 0) (h : Ranked 0 Γ x (prod A B)) :
    Ranked 0 Γ (right x) B :=
  .ap (selectType h hb) (.lam (.lam (.var rfl hb) hb) ha)

theorem testType (h : Ranked 0 Γ x A) (g : Ranked 0 Γ y B) :
    Ranked 0 Γ (test x y) A :=
  .ap (.lam (h.rename Nat.succ (by intros; assumption)) g.fits) g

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

theorem pairCut (x y : Tm) (σ : Nat → Tm) :
    (pair x y).sub σ = pair (x.sub σ) (y.sub σ) := by
  simp only [pair,Tm.sub,up]
  rfl

theorem testCut (x y : Tm) (σ : Nat → Tm) :
    (test x y).sub σ = test (x.sub σ) (y.sub σ) := by
  simp only [test,Tm.sub,up]

theorem testSteps (x y : Tm) : Steps (test x y) x := by
  simpa only [test,Tm.sub_wk] using Steps.beta y (x.ren Nat.succ)

theorem leftSteps (x y : Tm) : Steps (left (pair x y)) x := by
  have one : Steps (left (pair x y)) (.ap (.ap (.lam (.lam (.var 1))) x) y) := by
    simpa only [Tm.sub,Tm.sub_wk,Tm.first,pair,left,right] using
      Steps.beta (.lam (.lam (.var 1))) (.ap (.ap (.var 0) (x.ren Nat.succ)) (y.ren Nat.succ))
  exact one.trans ((Steps.ap (Steps.beta x (.lam (.var 1))) (.refl y)).trans (testSteps x y))

theorem rightSteps (x y : Tm) : Steps (right (pair x y)) y := by
  have one : Steps (right (pair x y)) (.ap (.ap (.lam (.lam (.var 0))) x) y) := by
    simpa only [Tm.sub,Tm.sub_wk,Tm.first,pair,left,right] using
      Steps.beta (.lam (.lam (.var 0))) (.ap (.ap (.var 0) (x.ren Nat.succ)) (y.ren Nat.succ))
  exact one.trans ((Steps.ap (Steps.beta x (.lam (.var 0))) (.refl y)).trans
    (Steps.beta y (.var 0)))

end TLCA12.Offset.Cyclic
