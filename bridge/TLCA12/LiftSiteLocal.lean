import TLCA12.LiftSiteTagWords

/-! The color-consistency requirement only concerns endpoint words
with the same tag. All slot lists and vertex sites are kept. -/
namespace TLCA12.Offset.LiftSite.Tags
open FomegaCollapse Scheme Network Palette

variable {V E X J C : Type} {D : Alphabet X} {G : Diagram V E X}
  {p : V → Option Tm} {r : Nat} {t : Tags G J} {m : Mark G C}

/-- A color is required at a word when the group supplies or receives
a comparison at that word. -/
inductive Demand (t : Tags G J) (m : Mark G C) : J → List X → C → Prop
  | give (e : E) : Demand t m (t.vertex (G.src e)) (G.give e) (m.send e)
  | take (e : E) : Demand t m (t.port e) (G.take e) (m.recv e)

variable [DecidableEq X]

def Agrees (t : Tags G J) (m : Mark G C) (D : Alphabet X) :=
  ∀ ⦃j u v c d⦄, t.Demand m j u c → t.Demand m j v d →
    Compatible D u v → c = d

omit [DecidableEq X] in
private theorem decompose {es : List E} {u : List (J ⊕ X)} {c : C}
    (h : (u,c) ∈ (t.code m).demands es) :
    ∃ j a, u = word j a ∧ t.Demand m j a c := by
  obtain ⟨e,_,mem⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp mem with h|h
  · cases h
    exact ⟨_,_,rfl,.give e⟩
  · cases List.mem_singleton.mp h
    exact ⟨_,_,rfl,.take e⟩

theorem markedMatches [DecidableEq J] (ok : t.Agrees m D) :
    (t.code m).Matches (alphabet J D) := by
  intro es u c hu v d hv h
  obtain ⟨a,f,rfl,hf⟩ := decompose hu
  obtain ⟨b,g,rfl,hg⟩ := decompose hv
  obtain ⟨rfl,compat⟩ := unmark h
  exact ok hf hg compat

theorem junctions (ok : t.Agrees m D) : m.Junctions D := by
  intro e f mem h
  have a : t.Demand m (t.vertex (G.src f)) (G.take e) (m.recv e) :=
    t.shared _ e mem ▸ Demand.take e
  exact ok a (.give f) h

variable [DecidableEq C]

theorem realize (ports : FiniteGraph E) (colors : FiniteGraph C) (ok : t.Agrees m D)
    (hr : 1 ≤ r) (h : Faces.Templates m.code p) : At D r G p := by
  classical
  exact strip t (Mark.realize ports colors (markedMatches ok) hr h)

theorem templates_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : t.Agrees m D) (plan : Schedulable D m.sites)
    (ac : Acyclic m.sites.d) (hr : 1 ≤ r) :
    At D r G p ↔ Faces.Templates m.code p :=
  ⟨Mark.extract fin ports colors plan ac,realize ports colors ok hr⟩

theorem criterion (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : t.Agrees m D) (plan : Schedulable D m.sites) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ Acyclic m.sites.d := by
  refine ⟨fun down => Mark.necessary fin ports plan (r := r)
    (fun u _ => down (fun v => some (u v))),?_⟩
  rintro ac p ⟨i,h⟩
  exact realize ports colors ok hr (Mark.extract fin ports colors plan ac h)

theorem normalCriterion (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : t.Agrees m D) (plan : Schedulable D m.sites) (hr : 1 ≤ r) :
    NormalLowers (fun i => At D i G) r ↔ Acyclic m.sites.d :=
  ⟨Mark.necessary fin ports plan,fun ac u _ =>
    (criterion fin ports colors ok plan hr).mpr ac (fun v => some (u v))⟩

theorem bounded_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (ok : t.Agrees m D) (plan : Schedulable D m.sites) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ ¬ LongPath.Long D G := by
  rw [criterion fin ports colors ok plan hr,Mark.long_iff fin colors (junctions ok) plan,
    Classical.not_not]

end TLCA12.Offset.LiftSite.Tags
