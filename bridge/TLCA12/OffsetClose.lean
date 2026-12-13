import TLCA12.Offset

/-! Quantify over all relevant parameters at the same order.
Discard unused higher kinds before binding the list. -/
namespace TLCA12.Offset
open FomegaCollapse Scheme

variable {r : Nat} {K W : List Kind} {j : Kind}

private theorem boundedSub {a : Con K j} (ha : a.Fits r)
    {s u : KSub K W} (h : ∀ ⦃k⦄ (x : KVar K k), k.order ≤ r → s x = u x) :
    a.sub s = a.sub u := by
  induction a generalizing W with
  | var x => exact h x ha
  | ap f x ih jh | arr f x ih jh =>
    simp only [Con.sub, ih ha.1 h, jh ha.2 h]
  | lam t ih | all _ t ih =>
    simp only [Con.sub]
    congr 1
    apply ih ha.2
    intro k x hk
    cases x with
    | top => rfl
    | old x => simp only [KSub.lift,h x hk]

/-- The substitutions project to a list with no kind above r and
include the surviving slots back at their original positions. -/
private theorem prune (r : Nat) (K : List Kind) :
    ∃ (W : List Kind) (δ : KSub K W) (ρ : KRen W K),
      Bounded r W ∧ KSub.Fits r δ ∧
      ∀ ⦃k⦄ (x : KVar K k), k.order ≤ r → (δ x).ren ρ = .var x := by
  induction K with
  | nil =>
    exact ⟨[],KSub.identity,fromEmpty [],by simp [Bounded],(by intro _ x; cases x),
      (by intro _ x; cases x)⟩
  | cons j K ih =>
    obtain ⟨W,δ,ρ,ok,fit,back⟩ := ih
    by_cases low : j.order ≤ r
    · refine ⟨j::W,δ.lift j,ρ.lift j,?_,fit.lift _,?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with eq | h
        · exact eq.symm ▸ low
        · exact ok k h
      · intro k x hk
        cases x with
        | top => rfl
        | old x =>
          change ((δ x).ren KRen.wk).ren (KRen.lift ρ j) = _
          rw [Con.ren_ren]
          exact (Con.ren_ren (δ x) ρ (KRen.wk (j := j))).symm.trans
            (congrArg (Con.ren KRen.wk) (back x hk))
    · let s : KSub (j::K) W := fun ⦃_⦄ x => match x with
        | .top => Con.dummy W j
        | .old z => δ z
      refine ⟨W,s,fun ⦃_⦄ x => .old (ρ x),ok,?_,?_⟩
      · intro k x hk
        cases x with
        | top => contradiction
        | old y => exact fit y hk
      · intro k x hk
        cases x with
        | top => contradiction
        | old y =>
          exact (Con.ren_ren (δ y) ρ (KRen.wk (j := j))).symm.trans
            (congrArg (Con.ren KRen.wk) (back y hk))

theorem restrict (r : Nat) (K : List Kind) :
    ∃ (W : List Kind) (δ : KSub K W) (ρ : KRen W K),
      Bounded r W ∧ KSub.Fits r δ ∧
      ∀ a : Con K .star, a.Fits r → (a.sub δ).ren ρ = a := by
  obtain ⟨W,δ,ρ,ok,fit,h⟩ := prune r K
  refine ⟨W,δ,ρ,ok,fit,fun a ha => ?_⟩
  rw [Con.sub_ren]
  exact (boundedSub (u := KSub.identity) ha h).trans (Con.sub_id a)

private theorem void (ρ : KRen [] W) : ρ = fromEmpty W := by
  funext _ x
  cases x

theorem bindAll {Γ : OCtx []} {t : Tm} {A : Con W .star}
    (ok : Bounded r W) (h : Ranked r (Γ.map (Con.ren (fromEmpty W))) t A) :
    Ranked r Γ t (Scheme.close A) := by
  induction W with
  | nil =>
    have id : Con.ren (fromEmpty []) (k := .star) = _root_.id := by
      funext T
      have eq : (fromEmpty []).toSub = KSub.identity := by funext _ x; cases x
      rw [Con.ren_eq_sub,eq,Con.sub_id]
      rfl
    rwa [id,List.map_id] at h
  | cons j W ih =>
    apply ih (A := .all j A) (fun k hk => ok k (List.mem_cons_of_mem _ hk))
    apply Ranked.gen _ (ok j List.mem_cons_self)
    simpa only [OCtx.wk,List.map_map,Function.comp_def,Con.ren_ren,
      void (W := j::W) (fun ⦃_⦄ x => KRen.wk (fromEmpty W x))] using h

end TLCA12.Offset
