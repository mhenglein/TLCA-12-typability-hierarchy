import TLCA12.FacesJoin
import TLCA12.Offset

/-! The two observable components of Peng's interpretation.
An external vertex uses the default points and carries no term obligation. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse

variable {K : List Kind} {V E X : Type}
  {Γ : OCtx K} {H : Con K .star} {m : Option Tm}

structure Node (Γ : OCtx K) (H : Con K .star) (m : Option Tm) where
  give : Env Form K → List Point → Point
  ask : Env Form K → List Point → Point → List Point
  give_ok ⦃ρ p⦄ : model.EnvOk ρ → Gam.pOk (model.ctx Γ ρ) p →
    (model.den H ρ).pos.ok Dim.id (give ρ p)
  ask_ok ⦃ρ p t⦄ : model.EnvOk ρ → Gam.pOk (model.ctx Γ ρ) p →
    (model.den H ρ).neg.ok Dim.id t → Gam.nOk (model.ctx Γ ρ) (ask ρ p t)
  give_nat ⦃ρ p⦄ (u : Dim) : model.EnvOk ρ → Gam.pOk (model.ctx Γ ρ) p →
    (model.den H ρ).pos.act Dim.id u (give ρ p) =
      give (model.actEnv ρ u) (Gam.pAct (model.ctx Γ ρ) u p)
  ask_nat ⦃ρ p t⦄ (u : Dim) : model.EnvOk ρ → Gam.pOk (model.ctx Γ ρ) p →
    (model.den H ρ).neg.ok Dim.id t →
    Gam.nAct (model.ctx Γ ρ) u (ask ρ p t) =
      ask (model.actEnv ρ u) (Gam.pAct (model.ctx Γ ρ) u p)
        ((model.den H ρ).neg.act Dim.id u t)
  sound ⦃a ρ p t⦄ : m = some a → model.EnvOk ρ → Gam.pOk (model.ctx Γ ρ) p →
    (model.den H ρ).neg.ok Dim.id t →
    Good (Gam.view (model.ctx Γ ρ) p (ask ρ p t)) a
      ((model.den H ρ).observe Dim.id (give ρ p) t)

theorem node (h : ∀ a, m = some a → Omega Γ a H) : Nonempty (Node Γ H m) := by
  cases m with
  | some a =>
    obtain ⟨s,w⟩ := (h a rfl).interpret
    refine ⟨s.fwd,s.bwd,fun ⦃_ _⦄ => w.fwd_ok,fun ⦃_ _ _⦄ => w.bwd_ok,w.fwd_nat,w.bwd_nat,?_⟩
    rintro a' ρ p t eq he hp ht
    cases eq
    exact w.sound he hp ht
  | none =>
    refine ⟨fun ρ _ => (model.den H ρ).pos.pt Dim.id,
      fun ρ _ _ => Gam.nBase (model.ctx Γ ρ),?_,?_,?_,?_,?_⟩
    · intro ρ p hρ _
      obtain ⟨_,a⟩ := model.den_ok H hρ
      exact a.pos.tr.pt_ok Dim.id
    · intro ρ p t hρ _ _
      exact (model.ctx_ok Γ hρ).nBase
    · intro ρ p u hρ _
      obtain ⟨_,a⟩ := model.den_ok H hρ
      rw [← model.den_nat H hρ]
      simpa using a.pos.laws.pt Dim.id u
    · intro ρ p t u hρ _ _
      rw [← model.ctx_nat Γ hρ]
      exact Gam.nBase_act (model.ctx_ok Γ hρ) u
    · intro a ρ p t eq
      contradiction

variable {G : Diagram V E X} {p : V → Option Tm} {A : V → Con K .star}
  {B : E → Con K .star}

abbrev Nodes (G : Diagram V E X) (p : V → Option Tm)
    (A : V → Con K .star) (B : E → Con K .star) :=
  ∀ v, Node ((G.slots v).map B) (A v) (p v)

noncomputable abbrev see (A : V → Con K .star) (ρ : Env Form K) (v : V) := model.den (A v) ρ

theorem context (B : E → Con K .star) (ρ : Env Form K) (es : List E) :
    model.ctx (es.map B) ρ = es.map (see B ρ) := by
  rw [Frame.ctx,List.map_map]
  rfl

theorem inputs {U : E → Form} {x : E → Point} (ok : ∀ e, (U e).pos.ok Dim.id (x e))
    (es : List E) : Gam.pOk (es.map U) (es.map x) := by
  induction es with
  | nil => simp
  | cons e es ih => exact Gam.pOk_cons.mpr ⟨ok e,ih⟩

theorem inputs_act {U : E → Form} {x : E → Point} (u : Dim) (es : List E) :
    Gam.pAct (es.map U) u (es.map x) =
      es.map (fun e => (U e).pos.act Dim.id u (x e)) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,Gam.pAct,ih]

namespace Nodes
variable (s : Nodes G p A B) (ρ : Env Form K) (x : E → Point) (t : V → Point)

abbrev value (v : V) := (s v).give ρ ((G.slots v).map x)
abbrev query (v : V) := (s v).ask ρ ((G.slots v).map x) (t v)

variable {ρ x t}

theorem value_ok (he : model.EnvOk ρ) (hp : ∀ e, (see B ρ e).pos.ok Dim.id (x e))
    (v : V) : (see A ρ v).pos.ok Dim.id (value s ρ x v) :=
  (s v).give_ok he (by rw [context]; exact inputs hp _)

theorem query_ok (he : model.EnvOk ρ) (hp : ∀ e, (see B ρ e).pos.ok Dim.id (x e))
    (ht : ∀ v, (see A ρ v).neg.ok Dim.id (t v)) (v : V) :
    Gam.nOk ((G.slots v).map (see B ρ)) (query s ρ x t v) := by
  rw [← context]
  exact (s v).ask_ok he (by rw [context]; exact inputs hp _) (ht v)

end Nodes
end TLCA12.Offset.Faces
