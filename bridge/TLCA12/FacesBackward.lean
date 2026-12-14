import TLCA12.FacesForward

/-! Send one joint demand back through each port and combine the
answers at its supplier. Changing a nonconsumer cannot affect a demand. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse Palette Network
noncomputable section

variable {K : List Kind} {V E X C : Type} {G : Diagram V E X}
  {p : V → Option Tm} {A : V → Con K .star} {B : E → Con K .star}
  {ρ : C → Env Form K} {l : Codes G C}

namespace Links
variable (a : Links l A B ρ) (s : Nodes G p A B)
variable [DecidableEq E] (vs : List V) (es : List E) (x : C → E → Point)

def reply (y : V × C → Point) (e : E) :=
  (a e).back (s.value (ρ (l.send e)) (x (l.send e)) (G.src e))
    (s.need vs (ρ (l.recv e)) (x (l.recv e)) (fun v => y (v,l.recv e)) e)

variable [DecidableEq V] [DecidableEq C]

def outgoing (l : Codes G C) (es : List E) (z : V × C) :=
  es.filter (fun e => (G.src e,l.send e) == z)

omit [DecidableEq E] in
theorem outgoing_iff {z : V × C} {e : E} :
    e ∈ outgoing l es z ↔ e ∈ es ∧ (G.src e,l.send e) = z := by
  simp [outgoing]

def answers (y : V × C → Point) (z : V × C) :=
  (outgoing l es z).map (reply a s vs x y)

def challenge (y : V × C → Point) (z : V × C) :=
  join (see A (ρ z.2) z.1) (answers a s vs es x y z)

variable {x}

theorem answers_ok (he : ∀ c, model.EnvOk (ρ c))
    (hp : ∀ c e, (see B (ρ c) e).pos.ok Dim.id (x c e)) {y : V × C → Point}
    (hy : ∀ z, (see A (ρ z.2) z.1).neg.ok Dim.id (y z)) (z : V × C) :
    ∀ t ∈ answers a s vs es x y z, (see A (ρ z.2) z.1).neg.ok Dim.id t := by
  intro t mem
  obtain ⟨e,found,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,rfl⟩ := (outgoing_iff es).mp found
  exact (a e).back_ok (s.value_ok (he _) (hp _) _)
    (s.need_ok vs (he _) (hp _) (fun v => hy (v,l.recv e)) e)

theorem challenge_dep (x : C → E → Point) (y y' : V × C → Point) (z : V × C)
    (eq : ∀ w, z ∈ l.graph w → y w = y' w) :
    challenge a s vs es x y z = challenge a s vs es x y' z := by
  unfold challenge answers
  congr 1
  apply List.map_congr_left
  intro e mem
  obtain ⟨_,rfl⟩ := (outgoing_iff es).mp mem
  unfold reply
  congr 1
  apply s.need_dep
  intro v used
  exact eq (v,l.recv e) (l.step.mpr ⟨e,used,rfl,rfl⟩)

theorem negative (all : ∀ e, e ∈ es)
    (fin : FiniteGraph (V × C)) (ac : Acyclic l.graph)
    (he : ∀ c, model.EnvOk (ρ c)) (hp : ∀ c e, (see B (ρ c) e).pos.ok Dim.id (x c e))
    (pos : ∀ e, x (l.recv e) e =
      (a e).send (s.value (ρ (l.send e)) (x (l.send e)) (G.src e))) :
    ∃ t : C → V → Point, (∀ c v, (see A (ρ c) v).neg.ok Dim.id (t c v)) ∧
      ∀ e, Good [s.output (ρ (l.send e)) (x (l.send e)) (t (l.send e)) (G.src e)] (.var 0)
        (s.input vs (ρ (l.recv e)) (x (l.recv e)) (t (l.recv e)) e) := by
  let ok (z : V × C) y := (see A (ρ z.2) z.1).neg.ok Dim.id y
  have seed : ∃ y : V × C → Point, ∀ z, ok z (y z) := by
    refine ⟨fun z => (see A (ρ z.2) z.1).neg.pt Dim.id,?_⟩
    intro z
    obtain ⟨_,h⟩ := model.den_ok (A z.1) (he z.2)
    exact h.neg.tr.pt_ok _
  have step (y : V × C → Point) (hy : ∀ z, ok z (y z)) (z : V × C) :
      ok z (challenge a s vs es x y z) :=
    join_ok (model.den_ok _ (he z.2)) (answers_ok a s vs es he hp hy z)
  obtain ⟨y,hy,eq⟩ := backward fin ac seed step (challenge_dep a s vs es x)
  refine ⟨fun c v => y (v,c),fun c v => hy (v,c),?_⟩
  intro e
  let z := (G.src e,l.send e)
  have posOk := s.value_ok (he (l.send e)) (hp (l.send e)) (G.src e)
  have negOk := s.need_ok vs (he (l.recv e)) (hp (l.recv e)) (fun v => hy (v,l.recv e)) e
  have g := (a e).good posOk negOk
  rw [← pos e] at g
  have mem : reply a s vs x y e ∈ answers a s vs es x y z :=
    List.mem_map.mpr ⟨e,(outgoing_iff es).mpr ⟨all e,rfl⟩,rfl⟩
  apply g.mono
  intro i T h
  have inj := List.getElem?_eq_some_iff.mp h
  have zero : i = 0 := by have := inj.choose; simp at this; exact this
  subst i
  cases h
  apply read_join (model.den_ok _ (he (l.send e))) posOk
    (answers_ok a s vs es he hp hy z) mem
  apply Good.var
  change some ((see A (ρ z.2) z.1).observe Dim.id _ (y z)) = _
  rw [eq z]
  rfl

end Links
end
end TLCA12.Offset.Faces
