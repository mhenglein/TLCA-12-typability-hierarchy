import TLCA12.FacesFixed
import TLCA12.FacesLink
import TLCA12.FacesView

/-! Evaluate each vertex in each environment. The positive result of a
supplier determines one input point for the port, shared across all users. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse Palette Network
noncomputable section

variable {K : List Kind} {V E X C : Type} {G : Diagram V E X}
  {p : V → Option Tm} {A : V → Con K .star} {B : E → Con K .star}
  {ρ : C → Env Form K} {l : Codes G C}

namespace Links
variable (a : Links l A B ρ) (s : Nodes G p A B)
variable [DecidableEq C]

def feed (y : V × C → Point) (c : C) (e : E) :=
  if l.recv e = c then (a e).send (y (G.src e,l.send e))
  else (see B (ρ c) e).pos.pt Dim.id

def emit (y : V × C → Point) (z : V × C) :=
  s.value (ρ z.2) (feed a y z.2) z.1

theorem feed_ok (he : ∀ c, model.EnvOk (ρ c)) {y : V × C → Point}
    (hy : ∀ z, (see A (ρ z.2) z.1).pos.ok Dim.id (y z)) (c e) :
    (see B (ρ c) e).pos.ok Dim.id (feed a y c e) := by
  unfold feed
  split
  next eq => subst c; exact (a e).send_ok (hy (G.src e,l.send e))
  next =>
    obtain ⟨_,h⟩ := model.den_ok (B e) (he c)
    exact h.pos.tr.pt_ok _

theorem emit_dep (y y' : V × C → Point) (z : V × C)
    (eq : ∀ w ∈ l.graph z, y w = y' w) : emit a s y z = emit a s y' z := by
  have same : (G.slots z.1).map (feed a y z.2) = (G.slots z.1).map (feed a y' z.2) := by
    apply List.map_congr_left
    intro e h
    unfold feed
    split
    next receive => rw [eq _ (l.step.mpr ⟨e,h,receive,rfl⟩)]
    next => rfl
  unfold emit Nodes.value
  rw [same]

theorem positive (fin : FiniteGraph (V × C)) (ac : Acyclic l.graph)
    (he : ∀ c, model.EnvOk (ρ c)) :
    ∃ x : C → E → Point, (∀ c e, (see B (ρ c) e).pos.ok Dim.id (x c e)) ∧
      ∀ e, x (l.recv e) e =
        (a e).send (s.value (ρ (l.send e)) (x (l.send e)) (G.src e)) := by
  let ok (z : V × C) y := (see A (ρ z.2) z.1).pos.ok Dim.id y
  have seed : ∃ y : V × C → Point, ∀ z, ok z (y z) := by
    refine ⟨fun z => (see A (ρ z.2) z.1).pos.pt Dim.id,?_⟩
    intro z
    obtain ⟨_,h⟩ := model.den_ok (A z.1) (he z.2)
    exact h.pos.tr.pt_ok _
  obtain ⟨y,hy,eq⟩ := forward (F := emit a s) fin ac seed
    (fun _ h z => s.value_ok (he z.2) (feed_ok a he h _) _) (emit_dep a s)
  refine ⟨feed a y,feed_ok a he hy,fun e => ?_⟩
  change feed a y _ _ = (a e).send (emit a s y (G.src e,l.send e))
  rw [← eq,feed,ite_eq_left rfl]

end Links
end
end TLCA12.Offset.Faces
