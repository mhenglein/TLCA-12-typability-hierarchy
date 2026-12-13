import TLCA12.SmallLeft

/-!
The identity fixes the domain's last variable in the codomain.
For self-application the domain must expand, so this last variable
cannot be hidden by a quantifier *inside* the domain.
-/
namespace TLCA12.Small.Left
open FomegaCollapse

variable {V : List Kind} {j : Kind} {z s : KSub V V} {P D A B : Con V .star}
  {x : KVar V .star} {Γ Δ : OCtx V}

/-- Global substitutions leave newly opened variables fresh. -/
structure Fresh (z s : KSub V V) (x : KVar V .star) : Prop where
  left : z x = .var x
  right : s x = .var x
  unique : ∀ y : KVar V .star, leaf (z y) = some x → y = x

theorem Fresh.top (z s : KSub V V) : Fresh (z.lift .star) (s.lift .star) .top := by
  refine ⟨rfl,rfl,?_⟩
  intro y e
  cases y with
  | top => rfl
  | old y =>
    rw [KSub.lift,leaf_ren] at e
    cases hy : leaf (z y) <;> rw [hy] at e <;> cases e

theorem Fresh.old (h : Fresh z s x) : Fresh (z.lift j) (s.lift j) (.old x) := by
  refine ⟨by rw [KSub.lift,h.left]; rfl,by rw [KSub.lift,h.right]; rfl,?_⟩
  intro y e
  cases y with
  | top => cases e
  | old y =>
    rw [KSub.lift,leaf_ren] at e
    apply congrArg KVar.old
    apply h.unique
    cases hy : leaf (z y) with
    | none => rw [hy] at e; contradiction
    | some a => rw [hy] at e; cases e; rfl

private theorem tie (idUse : Ranked 0 ((A.sub z)::Γ) (.var 0) (B.sub z))
    (fresh : Fresh z s x) (h : leaf A = some x) :
    leaf B = some x ∧ depth B = depth A := by
  have e : leaf (A.sub z) = some x := by
    rw [leaf_sub,h]
    change leaf (z x) = _
    rw [fresh.left]; rfl
  obtain ⟨eq,f⟩ := (useInfo idUse (A := A.sub z) rfl).2.1 x e
  rw [leaf_sub] at f
  have hb : leaf B = some x := by
    cases hb : leaf B with
    | none => rw [hb] at f; contradiction
    | some y => rw [hb] at f; exact congrArg some (fresh.unique y f)
  rw [depth_sub,depth_sub,h,hb] at eq
  exact ⟨hb,Nat.add_right_cancel eq⟩

private theorem tight (idUse : Ranked 0 ((A.sub z)::Γ) (.var 0) (B.sub z))
    (fresh : ∀ x, leaf A = some x → Fresh z s x) :
    Guard (depth A + 1) (depth (B.sub s) + 1) (.arr A B) := by
  refine .arr ?_
  intro W t ge
  rw [depth_sub] at ge
  cases ha : leaf A with
  | none =>
    rw [ha] at ge
    exact False.elim (Nat.not_succ_le_self _ ge)
  | some x =>
    have fx := fresh x ha
    obtain ⟨hb,eq⟩ := tie idUse fx ha
    rw [ha] at ge
    rw [depth_sub,depth_sub,hb,eq]
    simpa only [Option.map_some,Option.getD_some,fx.right,depth,Nat.add_zero] using ge

/-- Under the same leading quantifiers the identity enforces a lower
bound on the result of a call that the constant body f f cannot meet. -/
private theorem obstruction {V : List Kind} {z s : KSub V V} {P D : Con V .star}
    {Γ Δ : OCtx V} (fit : P.Fits 0)
    (seed : Ranked 0 Γ (.lam (.var 0)) (P.sub z))
    (step : Ranked 0 (D::Δ) (.lam (.ap (.var 1) (.var 1))) (P.sub s))
    (fresh : ∀ x, leaf P = some x → Fresh z s x)
    (eq : depth D = depth P) :
    ∃ q, Guard (depth P) q P ∧ ¬ Guard (depth D) q D := by
  cases splitP : P with
  | var y =>
    rw [splitP] at fit seed step fresh eq
    have f := fresh y rfl
    rw [Con.sub,f.left] at seed
    exact False.elim (Nat.lt_irrefl 0 (Jump.lambda_pos seed))
  | ap a b =>
    rw [splitP] at fit seed step fresh eq
    have bad := Con.Fits.order fit.1
    simp [Kind.order] at bad
  | arr A B =>
    rw [splitP] at fit seed step fresh eq
    have g := tight seed.inv_lam fresh
    refine ⟨_,g,fun d => ?_⟩
    have ge := (self step.inv_lam (A := D) rfl).2 _ d
    exact Nat.not_succ_le_self _ ge
  | all j T =>
    rw [splitP] at fit seed step fresh eq
    have f : ∀ y, leaf T = some y → Fresh (z.lift j) (s.lift j) y := by
      intro y e
      cases y with
      | top => exact Fresh.top z s
      | old y => exact (fresh y (from_all.mpr e)).old
    obtain ⟨q,g,bad⟩ := obstruction (P := T) (D := D.ren KRen.wk)
      (Δ := Δ.wk j) fit.2 (Jump.peel seed) (Jump.peel step) f
      (by rw [depth_ren]; exact eq)
    refine ⟨q,.all g,fun d => bad ?_⟩
    rw [depth_ren]
    exact d.ren _
termination_by sizeOf P
decreasing_by simp [splitP]; omega

theorem impossible (fit : P.Fits 0)
    (seed : Ranked 0 Γ (.lam (.var 0)) (P.sub z))
    (step : Ranked 0 (P::Δ) (.lam (.ap (.var 1) (.var 1))) (P.sub s)) : False := by
  have sealed : leaf P = none := by
    obtain ⟨W,ρ,A,B,_,_,body⟩ := step.body.opening
    have h := (self body (A := P.ren ρ) rfl).1
    rwa [leaf_ren,Option.map_eq_none_iff] at h
  obtain ⟨_,g,bad⟩ := obstruction fit seed step (by simp [sealed]) rfl
  exact bad g

end TLCA12.Small.Left
