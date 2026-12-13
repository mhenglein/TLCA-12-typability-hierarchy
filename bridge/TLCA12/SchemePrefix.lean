import FomegaCollapse

/-!
Closing a finite list of constructor parameters. Inversion follows
Peng's Ranked.Body.opening and also records the order of every binder.
-/
namespace TLCA12.Scheme
open FomegaCollapse

variable {r : Nat} {V W : List Kind} {Γ : OCtx V} {t : Tm} {A : Con V .star}

def Bounded (r : Nat) (V : List Kind) := ∀ j ∈ V, j.order ≤ r

def fromEmpty (V : List Kind) : KRen [] V := fun ⦃_⦄ x => nomatch x

def close : {V : List Kind} → Con V .star → Con [] .star
  | [], a => a
  | j :: _, a => close (.all j a)

theorem close_fits (v : Bounded r V) (ha : A.Fits r) : (close A).Fits r := by
  induction V with
  | nil => exact ha
  | cons j V ih =>
    exact ih (fun i hi => v i (List.mem_cons_of_mem _ hi))
      (A := .all j A) ⟨v _ List.mem_cons_self,ha⟩

private theorem empty_unique (ρ : KRen [] V) : ρ = fromEmpty V := by
  funext i x
  cases x

/-- Generalize under a closed declaration. -/
theorem introduce {D : Con [] .star} (v : Bounded r V)
    (h : Ranked r [D.ren (fromEmpty V)] t A) : Ranked r [D] t (close A) := by
  induction V with
  | nil =>
    have id : (fromEmpty []).toSub = KSub.identity := by funext i x; cases x
    rwa [Con.ren_eq_sub,id,Con.sub_id] at h
  | cons j V ih =>
    refine ih (fun i hi => v i (List.mem_cons_of_mem _ hi)) (A := .all j A)
      (.gen ?_ (v _ List.mem_cons_self))
    simp only [OCtx.wk,List.map_cons,List.map_nil,Con.ren_ren]
    rw [empty_unique (V := j :: V) (fun ⦃_⦄ x => KRen.wk (fromEmpty V x))]
    exact h

/-- Instantiate the entire prefix, from the oldest variable to the newest. -/
theorem eliminate {P : Con W .star} (v : Bounded r W)
    (h : Ranked r Γ t ((close P).ren (fromEmpty V)))
    (s : KSub W V) (hs : KSub.Fits r s) : Ranked r Γ t (P.sub s) := by
  induction W with
  | nil =>
    have eq : (fromEmpty V).toSub = s := by funext i x; cases x
    rwa [Con.ren_eq_sub,eq] at h
  | cons j W ih =>
    let u : KSub W V := fun ⦃_⦄ y => s (.old y)
    have g := ih (fun i hi => v i (List.mem_cons_of_mem _ hi)) (P := .all j P)
      h u (fun ⦃_⦄ y hy => hs (.old y) hy)
    have step := Ranked.inst (s .top) g (hs .top (v _ List.mem_cons_self))
    change Ranked r Γ t ((P.sub (u.lift j)).openAt (s .top)) at step
    have eq : (P.sub (u.lift j)).openAt (s .top) = P.sub s := by
      rw [Con.openAt,Con.sub_sub]
      congr 1
      funext i x
      cases x with
      | top => rfl
      | old y => exact Con.open_wk (u y) (s .top)
    rwa [eq] at step

theorem opening (h : Ranked.Body r t Γ A) (v : Bounded r V) :
    ∃ (W : List Kind) (ρ : KRen V W) (P Q : Con W .star), Bounded r W ∧
      P.Fits r ∧ Ranked.Domain r P A ∧ Ranked r (P :: Γ.map (Con.ren ρ)) t Q := by
  induction h with
  | @arr V Γ _ P Q e hp hb =>
    let ρ : KRen V V := fun ⦃_⦄ x => x
    have id : @Con.ren V V .star ρ = _root_.id := by
      funext U
      rw [Con.ren_eq_sub]
      exact U.sub_id
    refine ⟨V,ρ,P,Q,v,hp,.arr e KSub.identity (fun ⦃_⦄ _ h => h) ?_,?_⟩
    · rw [Con.sub_id]
      exact .refl _
    · rwa [id,List.map_id]
  | @all V Γ _ j _ e hj _ ih =>
    have w : Bounded r (j::V) := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | h
      · exact hj
      · exact v i h
    obtain ⟨W,ρ,P,Q,b,hp,d,h⟩ := ih w
    refine ⟨W,(fun ⦃_⦄ x => ρ (.old x)),P,Q,b,hp,.all e d,?_⟩
    simpa only [OCtx.wk,List.map_map,Function.comp_def,Con.ren_ren,KRen.wk] using h

theorem ambient (h : EndAt r t) :
    ∃ A : Con [] .star, Ranked r [] t (.arr A A) := by
  obtain ⟨V,A,typed⟩ := h
  let s : KSub V [] := fun ⦃j⦄ _ => Con.dummy [] j
  exact ⟨A.sub s,typed.sub s (fun ⦃_⦄ _ hj => Con.dummy_fits [] hj)⟩

end TLCA12.Scheme
