import TLCA12.CostProof

/-!
Track the domain of an arrow through a prefix of quantifiers.
Its origin lives in a possibly different kind context. Only the depth
of the raw substitution connecting the two is charged.
-/
namespace TLCA12.Cost
open FomegaCollapse Spine

variable {V W Z : List Kind} {j : Kind} {r H q d n i : Nat} {Γ Δ : OCtx V}
  {A B C : Con V .star} {P : Con W .star} {t f x : Tm} {σ : KSub V Z}

inductive Origin (r : Nat) {W} (P : Con W .star) (d : Nat) :
    {V : List Kind} → Con V .star → Prop where
  | arrow {V : List Kind} {A B T : Con V .star} (s : KSub W V) :
      T.Conv (.arr A B) → KSub.Fits r s → Shallow d s → A.Conv (P.sub s) → Origin r P d T
  | quant {V : List Kind} {T : Con V .star} {j U} :
      T.Conv (.all j U) → Origin r P d U → Origin r P d T

theorem Origin.widen (h : Origin r P d A) (le : d ≤ n) : Origin r P n A := by
  induction h with
  | arrow s e hs b eq => exact .arrow s e hs (fun ⦃_⦄ y => Nat.le_trans (b y) le) eq
  | quant e _ ih => exact .quant e ih

theorem Origin.change (h : Origin r P d A) (e : A.Conv B) : Origin r P d B := by
  cases h with
  | arrow s f g b eq => exact .arrow s (e.symm.trans f) g b eq
  | quant f h => exact .quant (e.symm.trans f) h

theorem Origin.sub (h : Origin r P d A) (k : KSub.Fits r σ) (b : Shallow n σ) :
    Origin r P (d+n) (A.sub σ) := by
  induction h generalizing Z with
  | arrow s e hs bs eq =>
    refine .arrow _ (e.sub σ) (hs.comp k) ?_ ?_
    · intro i v
      exact Nat.le_trans (sub_height (s v) _ b) (Nat.add_le_add_right (bs v) _)
    · simpa only [Con.sub_sub] using eq.sub σ
  | quant e _ ih => exact .quant (e.sub σ) (ih (k.lift _) (b.lift _))

theorem Origin.ren (h : Origin r P d A) (ρ : KRen V Z) : Origin r P d (A.ren ρ) := by
  rw [Con.ren_eq_sub]
  exact h.sub (n := 0) (fun ⦃_⦄ _ k => k) (fun ⦃_⦄ _ => Nat.zero_le _)

theorem Origin.opening {T : Con (j :: V) .star} (h : Origin r P d (.all j T))
    {b : Con V j} (k : b.Fits r) (l : height b ≤ H) :
    Origin r P (d+H) (T.openAt b) := by
  cases h with
  | arrow _ e => exact False.elim e.symm.arr_all
  | @quant _ _ j' _ e h =>
    have hkind := e.all_kind
    subst j'
    exact (h.change e.all_inj.symm).sub (KSub.Fits.first k) (shallowFirst l)

theorem Proof.lookupOrigin (p : Proof r H q Γ (.var i) A) (e : Γ[i]? = some B)
    (o : Origin r P d B) : Origin r P (d+q*H) A := by
  generalize he : Tm.var i = v at p
  induction p with
  | lam | ap => contradiction
  | var hx _ =>
    cases he
    rw [e] at hx
    cases hx
    exact o.widen (Nat.le_add_right _ _)
  | gen _ _ _ ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    refine .quant (.refl _) ?_
    exact (ih (by simp [OCtx.wk,e]) (o.ren KRen.wk) he).widen (Nat.le_add_right _ _)
  | inst b _ k l ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (ih e o he).opening k l
  | conv _ eq _ ih => exact (ih e o he).change eq

/-- Open at fresh variables. The two premises retain their original
budgets, regardless of how often we follow the argument of a call. -/
theorem Proof.split (p : Proof r H q Γ (.ap f x) A) :
    ∃ (Z : List Kind) (ρ : KRen V Z) (U T : Con Z .star),
      Proof r H q (Γ.map (Con.ren ρ)) f (.arr U T) ∧
      Proof r H q (Γ.map (Con.ren ρ)) x U ∧ height U ≤ H ∧
      ∀ {L : List Kind} {R : Con L .star} {a : Nat}, Origin r R a T →
        Origin r R (a+q*H) A := by
  generalize he : Tm.ap f x = v at p
  induction p with
  | var | lam => contradiction
  | @ap V Γ q _ _ U T hf hx l =>
    cases he
    let ρ : KRen V V := fun ⦃_⦄ y => y
    have h : @Con.ren V V .star ρ = id := by
      funext D
      rw [Con.ren_eq_sub]
      exact D.sub_id
    refine ⟨V,ρ,U,T,?_,?_,l,fun g => g.widen (Nat.le_add_right _ _)⟩
    · rwa [h,List.map_id]
    · rwa [h,List.map_id]
  | gen _ _ _ ih =>
    obtain ⟨Z,ρ,U,T,hf,hx,l,o⟩ := ih he
    refine ⟨Z,fun ⦃_⦄ y => ρ (.old y),U,T,?_,?_,l,?_⟩
    · apply Proof.weaken _ (Nat.le_refl _) (Nat.le_succ _)
      simpa only [OCtx.wk,List.map_map,Function.comp_def,Con.ren_ren,KRen.wk] using hf
    · apply Proof.weaken _ (Nat.le_refl _) (Nat.le_succ _)
      simpa only [OCtx.wk,List.map_map,Function.comp_def,Con.ren_ren,KRen.wk] using hx
    · intro L R a h
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact .quant (.refl _) ((o h).widen (Nat.le_add_right _ _))
  | inst b _ k hb ih =>
    obtain ⟨Z,ρ,U,T,hf,hx,l,o⟩ := ih he
    refine ⟨Z,ρ,U,T,hf.weaken (Nat.le_refl _) (Nat.le_succ _),
      hx.weaken (Nat.le_refl _) (Nat.le_succ _),l,?_⟩
    intro L R a h
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (o h).opening k hb
  | conv _ e _ ih =>
    obtain ⟨Z,ρ,U,T,hf,hx,l,o⟩ := ih he
    exact ⟨Z,ρ,U,T,hf,hx,l,fun h => (o h).change e⟩

end TLCA12.Cost
