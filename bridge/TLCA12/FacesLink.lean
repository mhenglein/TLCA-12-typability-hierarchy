import TLCA12.FacesNode
import TLCA12.PaletteCriterion

/-! Interpret one port at a fixed base valuation. Its source and target
observations live at the environments for two possibly different words. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse Palette Scheme

structure Link (A B : Form) where
  send : Point → Point
  back : Point → Point → Point
  send_ok ⦃x⦄ : A.pos.ok Dim.id x → B.pos.ok Dim.id (send x)
  back_ok ⦃x t⦄ : A.pos.ok Dim.id x → B.neg.ok Dim.id t → A.neg.ok Dim.id (back x t)
  good ⦃x t⦄ : A.pos.ok Dim.id x → B.neg.ok Dim.id t →
    Good [A.observe Dim.id x (back x t)] (.var 0) (B.observe Dim.id (send x) t)

variable {K : List Kind} {V E X C : Type} {G : Diagram V E X}
  {D : Alphabet X} {p : V → Option Tm} {r : Nat}

theorem link {U T : Con K .star} (h : Omega [U] (.var 0) T) :
    Nonempty (Link (model.den U (model.baseEnv K)) (model.den T (model.baseEnv K))) := by
  obtain ⟨s,w⟩ := h.interpret
  have he := model.baseOk K
  let ρ := model.baseEnv K
  let back (x t : Point) := s.bwd ρ [x] t
  refine ⟨fun x => s.fwd ρ [x],fun x t => Gam.pGet (back x t) 0,?_,?_,?_⟩
  · intro x hx
    exact w.fwd_ok he (Gam.pOk_cons.mpr ⟨hx,Gam.pOk_nil.mpr rfl⟩)
  · intro x t hx ht
    have hb : Gam.nOk [model.den U ρ] (back x t) :=
      w.bwd_ok he (Gam.pOk_cons.mpr ⟨hx,Gam.pOk_nil.mpr rfl⟩) ht
    cases e : back x t with
    | nil => rw [e] at hb; exact False.elim (Gam.nOk_cons_nil hb)
    | cons a as => rw [e] at hb; exact (Gam.nOk_cons.mp hb).1
  · intro x t hx ht
    have hp : Gam.pOk (model.ctx [U] ρ) [x] :=
      Gam.pOk_cons.mpr ⟨hx,Gam.pOk_nil.mpr rfl⟩
    have hb : Gam.nOk [model.den U ρ] (back x t) := w.bwd_ok he hp ht
    have g : Good (Gam.view [model.den U ρ] [x] (back x t)) (.var 0)
        ((model.den T ρ).observe Dim.id (s.fwd ρ [x]) t) := w.sound he hp ht
    cases e : back x t with
    | nil => rw [e] at hb; exact False.elim (Gam.nOk_cons_nil hb)
    | cons a as => rw [e] at g; exact g

abbrev Links (l : Codes G C) (A : V → Con K .star) (B : E → Con K .star)
    (ρ : C → Env Form K) :=
  ∀ e, Link (see A (ρ (l.send e)) (G.src e)) (see B (ρ (l.recv e)) e)

theorem interpret (l : Codes G C) {S : Action D r K}
    {A : V → Con K .star} {B : E → Con K .star}
    (h : Realizes G p S A B) :
    ∃ ρ : C → Env Form K, (∀ c, model.EnvOk (ρ c)) ∧
      Nonempty (Nodes G p A B) ∧ Nonempty (Links l A B ρ) := by
  let ρ c := model.subEnv (model.baseEnv K) (S.seq (l.word c))
  have base := model.baseOk K
  have den (U : Con K .star) (c) :
      model.den U (ρ c) = model.den (S.run (l.word c) U) (model.baseEnv K) := by
    rw [← S.seq_eq]
    exact (model.eval_sub U _ base).symm
  refine ⟨ρ,fun c _ y => model.eval_ok _ base,?_,?_⟩
  · exact ⟨fun v => Classical.choice (node (fun a ha => (h.term v a ha).omega))⟩
  · have edge (e) : Nonempty
        (Link (see A (ρ (l.send e)) (G.src e)) (see B (ρ (l.recv e)) e)) := by
      unfold see
      rw [den,den,← l.give,← l.take]
      exact link (h.edge e).omega
    exact ⟨fun e => Classical.choice (edge e)⟩

end TLCA12.Offset.Faces
