import TLCA12.WalkNormalField

/-! Every application factors through two independently typed
terms and a variable application at the original result type.
The intermediate types can carry implicit quantifiers. -/
namespace TLCA12.Offset.Fold
open FomegaCollapse

variable {r : Nat} {K : List Kind} {Γ : OCtx K} {A P Q : Con K .star}
  {s t : Tm}

private theorem reopenAt {j : Kind} {P : Con (j :: K) .star}
    {i : Nat} (hi : Γ[i]? = some (.all j P)) (fit : P.Fits r) (hj : j.order ≤ r) :
    Ranked r (OCtx.wk Γ j) (.var i) P := by
  have use : Ranked r (OCtx.wk Γ j) (.var i) ((Con.all j P).ren KRen.wk) :=
    .var (by simp [OCtx.wk,hi]) (Con.Fits.ren (a := Con.all j P) ⟨hj,fit⟩ _)
  have step := Ranked.inst (.var .top) use hj
  have eq : (P.ren (KRen.lift KRen.wk j)).openAt (.var .top) = P := by
    rw [Con.openAt,Con.ren_sub]
    refine Eq.trans ?_ (Con.sub_id P)
    congr 1
    funext i x
    cases x <;> rfl
  change Ranked r _ _ ((P.ren (KRen.lift KRen.wk j)).openAt (.var .top)) at step
  rwa [eq] at step

theorem closeTwo {j : Kind} {P Q A : Con (j :: K) .star} (h : Ranked r [P,Q] t A)
    (hj : j.order ≤ r) : Ranked r [.all j P,.all j Q] t (.all j A) := by
  apply Ranked.gen _ hj
  rw [← Tm.sub_id t]
  apply h.cut
  intro i T hi fit
  cases i with
  | zero =>
    have eq : P = T := by simpa using hi
    subst T
    exact reopenAt rfl fit hj
  | succ i =>
    cases i with
    | zero =>
      have eq : Q = T := by simpa using hi
      subst T
      exact reopenAt rfl fit hj
    | succ i => simp at hi

theorem app_split (h : Ranked r Γ (.ap s t) A) :
    ∃ P Q, Ranked r Γ s P ∧ Ranked r Γ t Q ∧
      Ranked r [P,Q] (.ap (.var 0) (.var 1)) A := by
  generalize eq : Tm.ap s t = v at h
  induction h with
  | var | lam => contradiction
  | ap f x =>
    cases eq
    exact ⟨_,_,f,x,.ap (.var rfl f.fits) (.var rfl x.fits)⟩
  | gen _ hj ih =>
    obtain ⟨P,Q,f,x,app⟩ := ih eq
    exact ⟨_,_,.gen f hj,.gen x hj,closeTwo app hj⟩
  | inst b _ hb ih =>
    obtain ⟨P,Q,f,x,app⟩ := ih eq
    exact ⟨P,Q,f,x,.inst b app hb⟩
  | conv _ e fit ih =>
    obtain ⟨P,Q,f,x,app⟩ := ih eq
    exact ⟨P,Q,f,x,.conv app e fit⟩

theorem pair_core {L : Con K .star}
    (h : Ranked r (L :: Γ) (.ap (.ap (.var 0) (s.ren Nat.succ)) (t.ren Nat.succ)) A) :
    ∃ P Q, Ranked r Γ s P ∧ Ranked r Γ t Q ∧
      Ranked r [L,P,Q] (.ap (.ap (.var 0) (.var 1)) (.var 2)) A := by
  obtain ⟨U,Q,fn,ht,outer⟩ := app_split h
  obtain ⟨R,P,head,hs,inner⟩ := app_split fn
  have var : Ranked r [L,P,Q] (.var 0) R := by
    have small : Ranked r [L] (.var 0) R :=
      alone (Γ := L :: Γ) (i := 0) (m := .var 0) rfl head
    apply Ranked.rename small id
    intro i T hi
    cases i with
    | zero => exact hi
    | succ i => simp at hi
  have partialApp : Ranked r [L,P,Q] (.ap (.var 0) (.var 1)) U := by
    apply Ranked.cut inner Tm.var
    intro i Y hi fit
    cases i with
    | zero =>
      have eq : R = Y := by simpa using hi
      exact eq ▸ var
    | succ i =>
      cases i with
      | zero => exact .var hi fit
      | succ i => simp at hi
  refine ⟨P,Q,Ranked.unrename _ hs (fun _ _ e => e),
    Ranked.unrename _ ht (fun _ _ e => e),?_⟩
  let send : Nat → Tm
    | 0 => .ap (.var 0) (.var 1)
    | _+1 => .var 2
  apply Ranked.cut outer send
  intro i Y hi fit
  cases i with
  | zero =>
    have eq : U = Y := by simpa using hi
    exact eq ▸ partialApp
  | succ i =>
    cases i with
    | zero => exact .var hi fit
    | succ i => simp at hi

end TLCA12.Offset.Fold
