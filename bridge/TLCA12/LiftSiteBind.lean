import TLCA12.LiftSiteCopies

/-! Close only the color parameters. Constructor variables for
selectors stay free. The argument is SchemePrefix with a base context. -/
namespace TLCA12.Offset.LiftSite
open FomegaCollapse Scheme Palette

variable {L W Z : List Kind} {i : Nat} {t : Tm}

theorem introBind {Γ : OCtx W} {A : Con (L ++ W) .star} (b : Bounded i L)
    (h : Ranked i (Γ.map (Con.ren (outerRen L W))) t A) :
    Ranked i Γ t (bind W L A) := by
  induction L with
  | nil =>
    have id : Con.ren (outerRen [] W) (k := .star) = _root_.id := by
      funext T
      have eq : (outerRen [] W).toSub = KSub.identity := by funext _ x; rfl
      rw [Con.ren_eq_sub,eq,Con.sub_id]
      rfl
    rwa [id,List.map_id] at h
  | cons j L ih =>
    refine ih (fun k hk => b k (List.mem_cons_of_mem _ hk)) (A := .all j A)
      (.gen ?_ (b _ List.mem_cons_self))
    simp only [OCtx.wk,List.map_map,Function.comp_def,Con.ren_ren]
    exact h

theorem elimBind {Γ : OCtx Z} {ρ : KRen W Z} {A : Con (L ++ W) .star}
    (b : Bounded i L) (h : Ranked i Γ t ((bind W L A).ren ρ))
    (s : KSub L Z) (hs : KSub.Fits i s) :
    Ranked i Γ t (A.sub (appendSub s ρ.toSub)) := by
  induction L with
  | nil =>
    rw [show appendSub s ρ.toSub = ρ.toSub from rfl,← Con.ren_eq_sub]
    exact h
  | cons j L ih =>
    let u : KSub L Z := fun ⦃_⦄ x => s (.old x)
    have g := ih (fun k hk => b k (List.mem_cons_of_mem _ hk)) (A := .all j A)
      h u (fun ⦃_⦄ x hx => hs (.old x) hx)
    have step := Ranked.inst (s .top) g (hs .top (b _ List.mem_cons_self))
    let v := appendSub u ρ.toSub
    change Ranked i Γ t ((A.sub (v.lift j)).openAt (s .top)) at step
    have eq : (A.sub (v.lift j)).openAt (s .top) = A.sub (appendSub s ρ.toSub) := by
      rw [Con.openAt,Con.sub_sub]
      congr 1
      funext k x
      cases x with
      | top => rfl
      | old y => exact Con.open_wk (v y) (s .top)
    rwa [eq] at step

end TLCA12.Offset.LiftSite
