import TLCA12.FacesSemantic
import TLCA12.FacesRealize

/-! Descent for separated words, with unrestricted port sharing.
The target code may change along with the alphabet and the order. -/
namespace TLCA12.Offset.Faces
open FomegaCollapse Network Palette Scheme

variable {V E X C Y : Type} {G : Diagram V E X} {D : Alphabet X} {D' : Alphabet Y}
  {p : V → Option Tm} {l : Codes G C} {i r : Nat} [DecidableEq C]

theorem transfer [DecidableEq Y] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (colors : FiniteGraph C) (ac : Acyclic l.graph)
    {f : C → List Y} (sep : ∀ c d, Compatible D' (f c) (f d) → c = d)
    (hr : 1 ≤ r) (h : At D i G p) : At D' r (l.relabel f) p :=
  realize (l := l.newCodes f) colors sep hr
    (template_change (extract fin ports colors ac h))

variable [DecidableEq X]

theorem templates_iff (fin : FiniteGraph V) (ports : FiniteGraph E)
    (colors : FiniteGraph C) (sep : l.Separate D) (ac : Acyclic l.graph)
    (hr : 1 ≤ r) : At D r G p ↔ Templates l p :=
  ⟨extract fin ports colors ac,realize colors sep hr⟩

theorem lower (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (sep : l.Separate D) (ac : Acyclic l.graph) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r := by
  rintro p ⟨i,h⟩
  exact realize colors sep hr (extract fin ports colors ac h)

theorem criterion (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (sep : l.Separate D) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ Acyclic l.graph :=
  ⟨fun down => Palette.necessary fin ports l (D := D) (r := r)
    (fun t _ => down (fun v => some (t v))),fun ac => lower fin ports colors sep ac hr⟩

theorem normalCriterion (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (sep : l.Separate D) (hr : 1 ≤ r) :
    NormalLowers (fun i => At D i G) r ↔ Acyclic l.graph :=
  ⟨Palette.necessary fin ports l,fun ac t _ => lower fin ports colors sep ac hr
    (fun v => some (t v))⟩

theorem bounded_iff (fin : FiniteGraph V) (ports : FiniteGraph E) (colors : FiniteGraph C)
    (sep : l.Separate D) (hr : 1 ≤ r) :
    Lowers (fun i => At D i G) r ↔ ¬ LongPath.Long D G := by
  rw [criterion fin ports colors sep hr,Codes.long_iff sep fin colors,Classical.not_not]

end TLCA12.Offset.Faces
