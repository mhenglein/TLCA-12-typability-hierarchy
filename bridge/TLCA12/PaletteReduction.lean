import TLCA12.PaletteCriterion

/-! Change the alphabet and the code words without changing the
incidence data. One ordinary term works at every positive order. -/
namespace TLCA12.Offset.Palette
open FomegaCollapse Scheme Network Adapter

variable {V E X Y C : Type} {G : Diagram V E X} {D : Alphabet X}
  {D' : Alphabet Y} {r i b : Nat} {p : V → Option Tm}

namespace Codes
variable (l : Codes G C)

def relabel (f : C → List Y) : Diagram V E Y :=
  ⟨G.slots,G.src,fun e => f (l.send e),fun e => f (l.recv e)⟩

def newCodes (f : C → List Y) : Codes (l.relabel f) C :=
  ⟨f,l.send,l.recv,fun _ => rfl,fun _ => rfl⟩

end Codes

namespace Groups

variable [DecidableEq C] (a : Groups G b) (l : Codes G C) (vs : Table V) (es : Table E)

theorem relabel_iff (f : C → List Y) :
    At D' r (l.relabel f) p ↔ Admits D' r f (a.wire l vs es) (a.rows vs es p) := by
  let d : Groups (l.relabel f) b := ⟨a.block,a.owner,a.shared⟩
  exact ⟨d.forward (l.newCodes f) vs es,d.backward (l.newCodes f) vs es⟩

/-- For an acyclic schedule, the argument does not inspect the alphabet.
It depends only on the grouping, the endpoints and the terms. -/
theorem universal (colors : FiniteGraph C) (ac : Acyclic (deps (a.wire l vs es)))
    (p : V → Option Tm) :
    ∃ t : Tm,
      (∀ i, At D i G p → Ordinary i 1 t) ∧
      ∀ (Y : Type) (_ : DecidableEq Y) (D' : Alphabet Y) (f : C → List Y),
        (∀ c d, Compatible D' (f c) (f d) → c = d) →
        ∀ r, 1 ≤ r → (At D' r (l.relabel f) p ↔ Ordinary r 1 t) := by
  obtain ⟨todo,plan,all⟩ := schedule (finiteSite b colors) ac
  refine ⟨program (a.wire l vs es) (a.rows vs es p) todo,?_,?_⟩
  · exact fun _ h => encode plan (a.forward l vs es h)
  · intro Y dec D' f sep r hr
    exact (a.relabel_iff l vs es f).trans (compiler plan all colors sep hr)

end Groups

variable [DecidableEq C] {l : Codes G C}

theorem relabel [DecidableEq Y] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (colors : FiniteGraph C) (loc : Local G) (ac : Acyclic l.graph)
    {f : C → List Y} (sep : ∀ c d, Compatible D' (f c) (f d) → c = d)
    (hr : 1 ≤ r) (h : At D i G p) : At D' r (l.relabel f) p := by
  obtain ⟨vs⟩ := table fin
  obtain ⟨es⟩ := table ports
  obtain ⟨a,faith⟩ := Groups.make vs loc
  exact (a.relabel_iff l vs es f).mpr
    (transport colors (a.acyclic vs es faith ac) sep hr (a.forward l vs es h))

theorem reduction [DecidableEq X] (fin : FiniteGraph V) (ports : FiniteGraph E)
    (colors : FiniteGraph C) (loc : Local G) (sep : l.Separate D)
    (ac : Acyclic l.graph) (p : V → Option Tm) :
    ∃ t : Tm, ∀ r, 1 ≤ r → (At D r G p ↔ Ordinary r 1 t) := by
  obtain ⟨vs⟩ := table fin
  obtain ⟨es⟩ := table ports
  obtain ⟨a,faith⟩ := Groups.make vs loc
  obtain ⟨todo,plan,all⟩ := schedule (finiteSite vs.n colors) (a.acyclic vs es faith ac)
  refine ⟨program (a.wire l vs es) (a.rows vs es p) todo,fun r hr => ?_⟩
  exact Iff.trans ⟨a.forward l vs es,a.backward l vs es⟩ (compiler plan all colors sep hr)

end TLCA12.Offset.Palette
