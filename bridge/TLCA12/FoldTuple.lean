import TLCA12.CyclicTriple

/-! Finite Church tuples for the finite-copy construction.

The empty tuple is the usual polymorphic unit.  A non-empty tuple is a
Church pair whose right component is another tuple.  The representation is
only used as a raw term: no normality claim is made here.
-/
namespace TLCA12.Offset.Fold
open FomegaCollapse

variable {r : Nat} {K : List Kind} {Γ : OCtx K}

def pairTy (A B : Con K .star) : Con K .star :=
  .all .star (.arr
    (.arr (A.ren KRen.wk) (.arr (B.ren KRen.wk) (.var .top))) (.var .top))

def packTy : OCtx K → Con K .star
  | [] => .all .star (.arr (.var .top) (.var .top))
  | A :: Γ => pairTy A (packTy Γ)

def pair (x y : Tm) : Tm :=
  .lam (.ap (.ap (.var 0) (x.ren Nat.succ)) (y.ren Nat.succ))

def unit : Tm := .lam (.var 0)

def pack : Nat → Tm
  | 0 => unit
  | n + 1 => pair (.var 0) ((pack n).ren Nat.succ)

def left (t : Tm) : Tm := .ap t (.lam (.lam (.var 1)))

def right (t : Tm) : Tm := .ap t (.lam (.lam (.var 0)))

def project : Nat → Tm → Tm
  | 0, t => left t
  | i + 1, t => project i (right t)

theorem pair_fits {A B : Con K .star} (ha : A.Fits r) (hb : B.Fits r) :
    (pairTy A B).Fits r :=
  ⟨Nat.zero_le _, ⟨ha.ren _, hb.ren _, Nat.zero_le _⟩, Nat.zero_le _⟩

theorem unit_typed : Ranked r Γ unit (packTy []) := by
  refine .gen (.lam (.var rfl (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)

theorem pair_typed {A B : Con K .star} {x y : Tm}
    (hx : Ranked r Γ x A) (hy : Ranked r Γ y B) :
    Ranked r Γ (pair x y) (pairTy A B) := by
  have hf := pair_fits hx.fits hy.fits
  refine .gen (.lam (.ap (.ap (.var rfl hf.2.1) ?_) ?_) hf.2.1) (Nat.zero_le _)
  · exact (hx.wk _).rename Nat.succ (by intros; assumption)
  · exact (hy.wk _).rename Nat.succ (by intros; assumption)

theorem pack_fits {ps : OCtx K} (ok : ∀ P ∈ ps, P.Fits r) :
    (packTy ps).Fits r := by
  induction ps with
  | nil => exact ⟨Nat.zero_le _, ⟨Nat.zero_le _, Nat.zero_le _⟩⟩
  | cons P ps ih =>
    apply pair_fits
    · exact ok P (by simp)
    · apply ih
      intro Q hQ
      exact ok Q (by simp [hQ])

theorem pack_typed {ps : OCtx K} (ok : ∀ P ∈ ps, P.Fits r) :
    Ranked r ps (pack ps.length) (packTy ps) := by
  induction ps with
  | nil => simpa [pack] using (unit_typed (r := r) (Γ := ([] : OCtx K)))
  | cons P ps ih =>
    have hx : Ranked r (P :: ps) (.var 0) P := .var rfl (ok P (by simp))
    have hy : Ranked r (P :: ps) ((pack ps.length).ren Nat.succ) (packTy ps) := by
      have old := ih (fun Q hQ => ok Q (by simp [hQ]))
      apply old.rename Nat.succ
      intro i T hi
      simpa using hi
    simpa [pack, packTy] using pair_typed hx hy

private theorem selectType {A B R : Con K .star} {t : Tm}
    (h : Ranked r Γ t (pairTy A B)) (hr : R.Fits r) :
    Ranked r Γ t (.arr (.arr A (.arr B R)) R) := by
  have j := Ranked.inst R h hr
  change Ranked r Γ t (.arr (.arr ((A.ren KRen.wk).openAt R)
    (.arr ((B.ren KRen.wk).openAt R) R)) R) at j
  simpa only [Con.open_wk] using j

theorem left_typed {A B : Con K .star} {t : Tm}
    (ha : A.Fits r) (hb : B.Fits r) (h : Ranked r Γ t (pairTy A B)) :
    Ranked r Γ (left t) A :=
  .ap (selectType h ha) (.lam (.lam (.var rfl ha) hb) ha)

theorem right_typed {A B : Con K .star} {t : Tm}
    (ha : A.Fits r) (hb : B.Fits r) (h : Ranked r Γ t (pairTy A B)) :
    Ranked r Γ (right t) B :=
  .ap (selectType h hb) (.lam (.lam (.var rfl hb) hb) ha)

theorem project_typed {ps : OCtx K} (ok : ∀ P ∈ ps, P.Fits r)
    {i : Nat} {P : Con K .star} (atI : ps[i]? = some P)
    {t : Tm} (h : Ranked r Γ t (packTy ps)) :
    Ranked r Γ (project i t) P := by
  induction ps generalizing Γ i P t with
  | nil => simp at atI
  | cons A ps ih =>
    cases i with
    | zero =>
      have e : A = P := by simpa using atI
      subst P
      exact left_typed (ok A (by simp))
        (pack_fits (r := r) (fun Q hQ => ok Q (by simp [hQ]))) h
    | succ i =>
      have tail : ps[i]? = some P := by simpa using atI
      exact ih (fun Q hQ => ok Q (by simp [hQ])) tail
        (right_typed (ok A (by simp))
          (pack_fits (r := r) (fun Q hQ => ok Q (by simp [hQ]))) h)

private theorem slide (x : Tm) (σ : Nat → Tm) (ρ : Nat → Nat) :
    (x.sub σ).ren ρ = x.sub (fun i => (σ i).ren ρ) := by
  induction x generalizing σ ρ with
  | var => rfl
  | ap f a ih jh => simp only [Tm.sub, Tm.ren, ih, jh]
  | lam x ih =>
    simp only [Tm.sub, Tm.ren, ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [Tm.lift, Tm.ren_ren]; rfl

private theorem up (x : Tm) (σ : Nat → Tm) :
    (x.ren Nat.succ).sub (Tm.lift σ) = (x.sub σ).ren Nat.succ := by
  rw [Tm.sub_ren, slide]
  rfl

private theorem pair_cut (x y : Tm) (σ : Nat → Tm) :
    (pair x y).sub σ = pair (x.sub σ) (y.sub σ) := by
  simp only [pair, Tm.sub, up]
  rfl

private theorem left_cut (t : Tm) (σ : Nat → Tm) :
    (left t).sub σ = left (t.sub σ) := by
  simp only [left, Tm.sub]
  rfl

private theorem right_cut (t : Tm) (σ : Nat → Tm) :
    (right t).sub σ = right (t.sub σ) := by
  simp only [right, Tm.sub]
  rfl

theorem project_cut (i : Nat) (t : Tm) (σ : Nat → Tm) :
    (project i t).sub σ = project i (t.sub σ) := by
  induction i generalizing t with
  | zero => exact left_cut t σ
  | succ i ih =>
    simp only [project]
    rw [ih, right_cut]

private theorem left_ren (t : Tm) (ρ : Nat → Nat) :
    (left t).ren ρ = left (t.ren ρ) := by
  simp only [left, Tm.ren]
  rfl

private theorem right_ren (t : Tm) (ρ : Nat → Nat) :
    (right t).ren ρ = right (t.ren ρ) := by
  simp only [right, Tm.ren]
  rfl

theorem project_ren (i : Nat) (t : Tm) (ρ : Nat → Nat) :
    (project i t).ren ρ = project i (t.ren ρ) := by
  induction i generalizing t with
  | zero => exact left_ren t ρ
  | succ i ih =>
    simp only [project]
    rw [ih, right_ren]

private theorem choose (x y : Tm) : Steps (.ap (.lam (x.ren Nat.succ)) y) x := by
  simpa only [Tm.sub_wk] using Steps.beta y (x.ren Nat.succ)

private theorem left_steps (x y : Tm) : Steps (left (pair x y)) x := by
  have one : Steps (left (pair x y))
      (.ap (.ap (.lam (.lam (.var 1))) x) y) := by
    simpa only [Tm.sub, Tm.sub_wk, Tm.first, pair, left] using
      Steps.beta (.lam (.lam (.var 1)))
        (.ap (.ap (.var 0) (x.ren Nat.succ)) (y.ren Nat.succ))
  have two : Steps (.ap (.lam (.lam (.var 1))) x)
      (.lam (x.ren Nat.succ)) := by
    simpa only [Tm.sub, Tm.sub_wk, Tm.lift, Tm.first] using
      Steps.beta x (.lam (.var 1))
  exact one.trans ((Steps.ap two (.refl y)).trans (choose x y))

private theorem right_steps (x y : Tm) : Steps (right (pair x y)) y := by
  have one : Steps (right (pair x y))
      (.ap (.ap (.lam (.lam (.var 0))) x) y) := by
    simpa only [Tm.sub, Tm.sub_wk, Tm.first, pair, right] using
      Steps.beta (.lam (.lam (.var 0)))
        (.ap (.ap (.var 0) (x.ren Nat.succ)) (y.ren Nat.succ))
  have two : Steps (.ap (.lam (.lam (.var 0))) x)
      (.lam (.var 0)) := by
    simpa only [Tm.sub, Tm.sub_wk, Tm.lift, Tm.first] using
      Steps.beta x (.lam (.var 0))
  exact one.trans ((Steps.ap two (.refl y)).trans (Steps.beta y (.var 0)))

private theorem steps_ren {x y : Tm} (ρ : Nat → Nat) (h : Steps x y) :
    Steps (x.ren ρ) (y.ren ρ) := by
  induction h generalizing ρ with
  | refl => exact .refl _
  | trans _ _ ih jh => exact .trans (ih ρ) (jh ρ)
  | ap _ _ ih jh => exact .ap (ih ρ) (jh ρ)
  | lam _ ih => exact .lam (ih (Tm.up ρ))
  | beta x t =>
    have e : (t.sub (Tm.first x)).ren ρ =
        (t.ren (Tm.up ρ)).sub (Tm.first (x.ren ρ)) := by
      rw [slide, Tm.sub_ren]
      congr 1
      funext i
      cases i <;> rfl
    have hb := Steps.beta (x.ren ρ) (t.ren (Tm.up ρ))
    simpa only [Tm.ren] using (e.symm ▸ hb)

private theorem project_congr {i : Nat} {x y : Tm} (h : Steps x y) :
    Steps (project i x) (project i y) := by
  induction i generalizing x y with
  | zero => exact .ap h (.refl _)
  | succ i ih => exact ih (.ap h (.refl _))

theorem project_steps {n i : Nat} (lt : i < n) :
    Steps (project i (pack n)) (.var i) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simpa [project, pack] using left_steps (.var 0) ((pack n).ren Nat.succ)
    | succ i =>
      have tail : Steps (project i (pack n)) (.var i) := ih (by omega)
      have shifted := steps_ren Nat.succ tail
      have picked := project_congr (i := i)
        (right_steps (.var 0) ((pack n).ren Nat.succ))
      rw [project_ren] at shifted
      simpa [project, pack, Tm.ren] using picked.trans shifted

end TLCA12.Offset.Fold
