import TLCA12.Offset

/-!
Keep the result as well as the domain when opening the type of
a shared abstraction. The two calls will use different instances.
The proof follows Peng's Ranked.Domain and Body.opening.
-/
namespace TLCA12.Offset.Mismatch
open FomegaCollapse

inductive Range (r : Nat) {W} (Q : Con W .star) :
    {V : List Kind} → Con V .star → Prop where
  | arr {V} {T A B : Con V .star} (e : T.Conv (.arr A B))
      (s : KSub W V) (hs : KSub.Fits r s) (eb : B.Conv (Q.sub s)) : Range r Q T
  | all {V} {T : Con V .star} {i A} :
      T.Conv (.all i A) → Range r Q A → Range r Q T

variable {V W Z : List Kind} {r i : Nat} {j : Kind} {t : Tm} {Γ : OCtx V}
  {A B T : Con V .star} {Q : Con W .star}

theorem Range.conv (h : Range r Q A) (e : A.Conv T) : Range r Q T := by
  cases h with
  | arr d s hs eb => exact .arr (.trans e.symm d) s hs eb
  | all d hb => exact .all (.trans e.symm d) hb

theorem Range.sub (h : Range r Q A) {s : KSub V Z} (hs : KSub.Fits r s) :
    Range r Q (A.sub s) := by
  induction h generalizing Z with
  | arr e g hg eb =>
    refine .arr (e.sub s) _ (hg.comp hs) ?_
    simpa only [Con.sub_sub] using eb.sub s
  | all e _ ih => exact .all (e.sub s) (ih (hs.lift _))

theorem Range.ren (h : Range r Q A) (ρ : KRen V Z) : Range r Q (A.ren ρ) := by
  rw [Con.ren_eq_sub]
  exact h.sub (s := ρ.toSub) (fun ⦃_⦄ _ h => h)

theorem Range.inst {P : Con (j :: V) .star} (h : Range r Q (.all j P))
    {b : Con V j} (hb : b.Fits r) : Range r Q (P.openAt b) := by
  cases h with
  | arr e => exact False.elim e.symm.arr_all
  | @all _ _ k U e ht =>
    have hk := e.all_kind
    subst k
    exact (ht.conv e.all_inj.symm).sub (KSub.Fits.first hb)

theorem range_var (h : Ranked r Γ (.var i) A) (e : Γ[i]? = some B)
    (d : Range r Q B) : Range r Q A := by
  generalize he : Tm.var i = v at h
  induction h with
  | lam | ap => contradiction
  | var hx _ =>
    cases he
    rw [e] at hx
    cases hx
    exact d
  | gen _ _ ih =>
    exact .all (.refl _) (ih (by simp [OCtx.wk,e]) (d.ren KRen.wk) he)
  | inst b _ hb ih => exact (ih e d he).inst hb
  | conv _ eq _ ih => exact (ih e d he).conv eq

/-- Both templates come from the same opening of the abstraction.
The two instance relations will be used on separate occurrences. -/
theorem templates (h : Ranked.Body r t Γ A) :
    ∃ (W : List Kind) (ρ : KRen V W) (P Q : Con W .star),
      P.Fits r ∧ Ranked.Domain r P A ∧ Range r Q A ∧
      Ranked r (P :: Γ.map (Con.ren ρ)) t Q := by
  induction h with
  | @arr V Γ _ P Q e hp hb =>
    let ρ : KRen V V := fun ⦃_⦄ y => y
    have hid : @Con.ren V V .star ρ = id := by
      funext U
      rw [Con.ren_eq_sub]
      exact U.sub_id
    have ok : KSub.Fits r (KSub.identity (V := V)) := fun ⦃_⦄ _ h => h
    refine ⟨V,ρ,P,Q,hp,.arr e _ ok ?_,.arr e _ ok ?_,?_⟩
    · rw [Con.sub_id]; exact .refl _
    · rw [Con.sub_id]; exact .refl _
    · rwa [hid,List.map_id]
  | all e _ _ ih =>
    obtain ⟨Z,ρ,P,Q,hP,hD,hR,ht⟩ := ih
    refine ⟨Z,(fun ⦃_⦄ x => ρ (.old x)),P,Q,hP,.all e hD,.all e hR,?_⟩
    simpa only [OCtx.wk,List.map_map,Function.comp_def,Con.ren_ren,KRen.wk] using ht

end TLCA12.Offset.Mismatch
