import TLCA12.PaletteClose

/-! Unlike separate domain and range inversions, one joint opening
retains the same constructor substitution for both ends of a call.
Adapted from Ranked.Body and MismatchRange. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme

variable {V W Z : List Kind} {r : Nat} {j : Kind}
  {t : Tm} {Γ : OCtx V} {A B T : Con V .star}
  {P Q : Con W .star}

inductive JointRange (r : Nat) {W : List Kind} (P Q : Con W .star) :
    {V : List Kind} → Con V .star → Prop where
  | arr {V : List Kind} {T A B : Con V .star}
      (e : T.Conv (.arr A B))
      (s : KSub W V) (hs : KSub.Fits r s)
      (ea : A.Conv (P.sub s))
      (eb : B.Conv (Q.sub s)) : JointRange r P Q T
  | all {V : List Kind} {T : Con V .star} {i : Kind} {A : Con (i :: V) .star}
      (e : T.Conv (.all i A)) : JointRange r P Q A → JointRange r P Q T

theorem JointRange.conv (h : JointRange r P Q A) (e : A.Conv T) : JointRange r P Q T := by
  cases h with
  | arr d s hs ea eb => exact .arr (.trans e.symm d) s hs ea eb
  | all d hb => exact .all (.trans e.symm d) hb

theorem JointRange.sub (h : JointRange r P Q A) {s : KSub V Z}
    (hs : KSub.Fits r s) : JointRange r P Q (A.sub s) := by
  induction h generalizing Z with
  | arr e g hg ea eb =>
    refine .arr (e.sub s) _ (hg.comp hs) ?_ ?_
    · simpa only [Con.sub_sub] using ea.sub s
    · simpa only [Con.sub_sub] using eb.sub s
  | all e _ ih => exact .all (e.sub s) (ih (hs.lift _))

theorem JointRange.ren (h : JointRange r P Q A) (ρ : KRen V Z) :
    JointRange r P Q (A.ren ρ) := by
  rw [Con.ren_eq_sub]
  exact h.sub (s := ρ.toSub) (fun ⦃_⦄ _ h => h)

theorem JointRange.inst {P Q : Con W .star} {T : Con (j :: V) .star}
    (h : JointRange r P Q (.all j T)) {b : Con V j} (hb : b.Fits r) :
    JointRange r P Q (T.openAt b) := by
  cases h with
  | arr e => exact False.elim e.symm.arr_all
  | @all _ _ k U e ht =>
    have hk := e.all_kind
    subst k
    exact (ht.conv e.all_inj.symm).sub (KSub.Fits.first hb)

theorem joint_var {i : Nat} (h : Ranked r Γ (.var i) A)
    (e : Γ[i]? = some B) (d : JointRange r P Q B) : JointRange r P Q A := by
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

theorem JointRange.templates (h : Ranked.Body r t Γ A) :
    ∃ (W : List Kind) (ρ : KRen V W) (P Q : Con W .star),
      P.Fits r ∧ JointRange r P Q A ∧
      Ranked r (P :: Γ.map (Con.ren ρ)) t Q := by
  induction h with
  | @arr V Γ _ P Q e hp hb =>
    let ρ : KRen V V := fun ⦃_⦄ y => y
    have hid : @Con.ren V V .star ρ = id := by
      funext U
      rw [Con.ren_eq_sub]
      exact U.sub_id
    have ok : KSub.Fits r (KSub.identity (V := V)) :=
      fun ⦃_⦄ _ h => h
    have ep : P.Conv (P.sub (KSub.identity (V := V))) := by
      simpa only [Con.sub_id] using (Con.Conv.refl P)
    have eq : Q.Conv (Q.sub (KSub.identity (V := V))) := by
      simpa only [Con.sub_id] using (Con.Conv.refl Q)
    refine ⟨V,ρ,P,Q,hp,.arr e _ ok ep eq,?_⟩
    rwa [hid,List.map_id]
  | all e _ _ ih =>
    obtain ⟨Z,ρ,P,Q,hP,hJ,ht⟩ := ih
    refine ⟨Z,(fun ⦃_⦄ x => ρ (.old x)),P,Q,hP,.all e hJ,?_⟩
    simpa only [OCtx.wk,List.map_map,Function.comp_def,Con.ren_ren,KRen.wk] using ht

end TLCA12.Offset.Palette
