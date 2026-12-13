import TLCA12.CostDomain

/-!
Opening a prefix adds the written costs of the arguments, before
normalization. Only a fixed number of openings are needed per occurrence.
-/
namespace TLCA12.Cost
open FomegaCollapse Spine

variable {V W Z : List Kind} {j : Kind} {r H q d n i : Nat} {Γ Δ : OCtx V}
  {A B C : Con V .star} {P : Con W .star} {t f x : Tm} {σ : KSub V Z}

def grow (q H : Nat) := H + q*H

theorem grow_succ : grow (q+1) H = grow q H + H := by
  rw [grow,grow,Nat.succ_mul,Nat.add_assoc]

theorem base_le : H ≤ grow q H := Nat.le_add_right _ _

theorem Proof.application (p : Proof r H q Γ (.ap f x) A) :
    ∃ U T, Proof r (grow q H) q Γ f (.arr U T) ∧
      Proof r (grow q H) q Γ x U ∧ height U ≤ grow q H := by
  generalize he : Tm.ap f x = v at p
  induction p with
  | var | lam => contradiction
  | ap hf hx h =>
    cases he
    exact ⟨_,_,hf.weaken base_le (Nat.le_refl _),hx.weaken base_le (Nat.le_refl _),
      Nat.le_trans h base_le⟩
  | @gen V _ _ _ j _ _ k l ih =>
    obtain ⟨U,T,hf,hx,h⟩ := ih he
    have fit := KSub.Fits.first (Con.dummy_fits V k)
    have cost := shallowFirst (show height (Con.dummy V j) ≤ H from (dummyHeight V j) ▸ l)
    have f' := hf.sub fit cost
    have x' := hx.sub fit cost
    rw [OCtx.open_wk, Con.sub] at f'
    rw [OCtx.open_wk] at x'
    rw [grow_succ]
    exact ⟨_,_,f'.weaken (Nat.le_refl _) (Nat.le_succ _),
      x'.weaken (Nat.le_refl _) (Nat.le_succ _),
      Nat.le_trans (sub_height U _ cost) (Nat.add_le_add_right h _)⟩
  | inst _ _ _ _ ih =>
    obtain ⟨U,T,hf,hx,h⟩ := ih he
    rw [grow_succ]
    exact ⟨U,T,hf.weaken (Nat.le_add_right _ _) (Nat.le_succ _),
      hx.weaken (Nat.le_add_right _ _) (Nat.le_succ _),Nat.le_trans h (Nat.le_add_right _ _)⟩
  | conv _ _ _ ih => exact ih he

/-- Arrow introduction underneath its still unopened generalizations. -/
inductive View (r H : Nat) (t : Tm) : Nat → {V : List Kind} → OCtx V → Con V .star → Prop where
  | arrow {V : List Kind} {Γ : OCtx V} {q T A B} :
      Con.Conv T (.arr A B) → A.Fits r → Proof r H q (A :: Γ) t B → View r H t q Γ T
  | quant {V : List Kind} {Γ : OCtx V} {q T j U} :
      Con.Conv T (.all j U) → j.order ≤ r → kindCost j ≤ H →
      View r H t q (Γ.wk j) U → View r H t (q+1) Γ T

theorem View.change (p : View r H t q Γ A) (e : A.Conv B) : View r H t q Γ B := by
  cases p with
  | arrow f h b => exact .arrow (e.symm.trans f) h b
  | quant f h l b => exact .quant (e.symm.trans f) h l b

theorem View.weaken (p : View r H t q Γ A) (le : H ≤ d) (k : q ≤ n) :
    View r d t n Γ A := by
  induction p generalizing n with
  | arrow e h b => exact .arrow e h (b.weaken le k)
  | quant e h l _ ih =>
    cases n with
    | zero => contradiction
    | succ n => exact .quant e h (Nat.le_trans l le) (ih (Nat.le_of_succ_le_succ k))

theorem View.sub (p : View r H t q Γ A) (k : KSub.Fits r σ) (b : Shallow d σ) :
    View r (H+d) t q (Γ.map (Con.sub σ)) (A.sub σ) := by
  induction p generalizing Z with
  | arrow e h body => exact .arrow (e.sub _) (h.sub k) (body.sub k b)
  | quant e h l _ ih =>
    apply View.quant (e.sub _) h (by omega)
    simpa only [OCtx.sub_wk] using ih (k.lift _) (b.lift _)

theorem Proof.view (p : Proof r H q Γ (.lam t) A) : View r (grow q H) t q Γ A := by
  generalize he : Tm.lam t = v at p
  induction p with
  | var | ap => contradiction
  | lam h f =>
    cases he
    exact .arrow (.refl _) f (h.weaken base_le (Nat.le_refl _))
  | gen _ k l ih =>
    rw [grow_succ]
    exact .quant (.refl _) k (Nat.le_trans l (Nat.le_add_left _ _))
      ((ih he).weaken (Nat.le_add_right _ _) (Nat.le_refl _))
  | @inst _ _ _ _ j _ b _ k l ih =>
    rw [grow_succ]
    cases ih he with
    | arrow e => exact False.elim e.symm.arr_all
    | @quant _ _ _ _ j' _ e _ _ view =>
      have hk := e.all_kind
      subst j'
      have h := (view.change e.all_inj.symm).sub (KSub.Fits.first k) (shallowFirst l)
      rw [OCtx.open_wk] at h
      exact h.weaken (Nat.le_refl _) (by omega)
  | conv _ e _ ih => exact (ih he).change e

theorem View.fresh (p : View r H t q Γ A) :
    ∃ (W : List Kind) (ρ : KRen V W) (P Q : Con W .star),
      P.Fits r ∧ Origin r P 0 A ∧ Proof r H q (P :: Γ.map (Con.ren ρ)) t Q := by
  induction p with
  | @arrow V Γ _ _ P Q e k b =>
    let ρ : KRen V V := fun ⦃_⦄ x => x
    have idRen : @Con.ren V V .star ρ = id := by
      funext D
      rw [Con.ren_eq_sub]
      exact D.sub_id
    refine ⟨V,ρ,P,Q,k,.arrow KSub.identity e (fun ⦃_⦄ _ h => h)
      (fun ⦃_⦄ _ => Nat.zero_le _) ?_,?_⟩
    · rw [Con.sub_id]
      exact .refl _
    · rwa [idRen,List.map_id]
  | quant e _ _ _ ih =>
    obtain ⟨W,ρ,P,Q,k,o,b⟩ := ih
    refine ⟨W,fun ⦃_⦄ x => ρ (.old x),P,Q,k,.quant e o,?_⟩
    apply Proof.weaken _ (Nat.le_refl _) (Nat.le_succ _)
    simpa only [OCtx.wk,List.map_map,Function.comp_def,Con.ren_ren,KRen.wk] using b

theorem View.forget (p : View r H t q Γ A) :
    ∃ U T, Proof r (grow q H) q (U :: Γ) t T := by
  induction p with
  | arrow _ _ b => exact ⟨_,_,b.weaken base_le (Nat.le_refl _)⟩
  | @quant V _ _ _ j _ _ k l _ ih =>
    obtain ⟨U,T,b⟩ := ih
    have cost := shallowFirst (show height (Con.dummy V j) ≤ H from (dummyHeight V j) ▸ l)
    have h := b.sub (KSub.Fits.first (Con.dummy_fits V k)) cost
    rw [List.map_cons,OCtx.open_wk] at h
    rw [grow_succ]
    exact ⟨_,_,h.weaken (Nat.le_refl _) (Nat.le_succ _)⟩

end TLCA12.Cost
