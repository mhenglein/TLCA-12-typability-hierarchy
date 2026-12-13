import TLCA12.ColorRead

/-! Exact preservation at atomic interfaces, including repeated free
names. For a simple arrow the padding is confined to its children. -/
namespace TLCA12.Color
open FomegaCollapse

variable {K : List Kind} {Γ : List (Simple K)} {m : Tm} {s : Simple K}
  {xs ys : List Point}

private theorem inputs (h : Gam.pOk (model.ctx (Γ.map Simple.source) (named K)) xs)
    (j : Gam.nOk (model.ctx (Γ.map Simple.source) (named K)) ys) :
    Gam.view (model.ctx (Γ.map Simple.source) (named K)) xs ys =
      Γ.map (fun a => coat a.paint) := by
  induction Γ generalizing xs ys with
  | nil => simp
  | cons s Γ ih =>
    cases xs with
    | nil => simp at h
    | cons x xs =>
      cases ys with
      | nil => simp at j
      | cons y ys =>
        simp only [List.map_cons, Frame.ctx_cons, Gam.pOk_cons, Gam.nOk_cons] at h j
        simp only [List.map_cons, Frame.ctx_cons, Gam.view, s.seen, Tree.act_id, ih h.2 j.2]

theorem bare (h : Omega (Γ.map Simple.source) m s.source) :
    Good (Γ.map Simple.paint) m s.paint := by
  obtain ⟨_,win⟩ := h.interpret
  have env := namedOk K
  have hp := (model.ctx_ok (Γ.map Simple.source) env).pBase
  obtain ⟨_,real⟩ := model.den_ok s.source env
  have hn := real.neg.tr.pt_ok Dim.id
  have out := win.sound env hp hn
  rw [inputs hp (win.bwd_ok env hp hn),s.seen,Tree.act_id] at out
  apply Good.vac
  apply out.mono
  intro i X hx
  rw [List.getElem?_map] at hx
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hx
  apply Good.gen
  apply Good.var
  simp [hu]

theorem padded (h : Omega (Γ.map Simple.source) m s.source) :
    ∃ b, ∀ k ≥ b, Ranked 1 (Γ.map (Simple.target k)) m (s.target k) := by
  obtain ⟨b,hb⟩ := realize (bare h) K
  exact ⟨b,fun k hk => by simpa only [List.map_map,Function.comp_def,decode_tree] using hb k hk⟩

theorem exactAtoms (G : List (KVar K .star)) (x : KVar K .star) (m : Tm) :
    Omega (G.map Con.var) m (.var x) ↔ Ranked 1 (G.map Con.var) m (.var x) := by
  refine ⟨fun h => ?_,fun h => h.omega⟩
  have src : Omega ((G.map Simple.atom).map Simple.source) m (Simple.atom x).source := by
    simpa only [List.map_map,Function.comp_def,Simple.source] using h
  obtain ⟨b,hb⟩ := padded src
  simpa only [List.map_map,Function.comp_def,Simple.target] using hb b (Nat.le_refl _)

end TLCA12.Color
