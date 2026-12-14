import TLCA12.SpanTestClasses

/-! Exact implication between two arbitrary uniform tests, possibly on different alphabets. -/
namespace TLCA12.Offset.SpanTest
open FomegaCollapse Scheme Network Adapter PairShape

variable {X Y Z V E : Type} {G : Diagram V E X} {p : V → Option Tm}
  {D : Alphabet Y} {F : Alphabet Z} {a b : List Y} {c d : List Z}

variable [DecidableEq Y] [DecidableEq Z]

def Includes (G : Diagram V E X) (D : Alphabet Y) (a b : List Y)
    (F : Alphabet Z) (c d : List Z) :=
  (¬ Heights G.d → Divides F d c → Divides D b a) ∧
  (¬ Shallow G → Compatible F c d → Compatible D a b)

omit [DecidableEq Y] in
theorem prefixCompatible (h : Divides F d c) : Compatible F c d := by
  obtain ⟨u,e⟩ := h
  intro x y r
  right
  rw [e.watch_eq r]
  exact ⟨watch x y u,(List.filter_append d u).symm⟩

theorem transfer (f : Includes G D a b F c d) (h : Accepts G D a b p) :
    Accepts G F c d p := by
  obtain ⟨g,l,u⟩ := three.mp h
  have m (z : Compatible F c d) : One G p 0 := by
    by_cases s : Shallow G
    · exact ordinary ((any_ordinary s).mp g)
    exact l (f.2 s z)
  refine three.mpr ⟨g,m,fun e => ?_⟩
  by_cases a : Heights G.d
  · exact (one_ordinary a).mp (m (prefixCompatible e))
  exact u (f.1 a e)

theorem shortProbe : Accepts G D a b (Probe.labels G.d) ↔ Shallow G ∨ ¬ Compatible D a b :=
  Probe.uniform (constantWords G a b)

theorem fromProbe
    (h : Accepts G D a b (Probe.labels G.d) → Accepts G F c d (Probe.labels G.d)) :
    ¬ Shallow G → Compatible F c d → Compatible D a b := by
  intro deep ok
  apply Classical.byContradiction
  intro u
  exact ((shortProbe.mp (h (shortProbe.mpr (.inr u)))).resolve_left deep) ok

theorem implication :
    (∀ p, Accepts G D a b p → Accepts G F c d p) ↔ Includes G D a b F c d := by
  refine ⟨fun h => ⟨?_,?_⟩,fun g _ => transfer g⟩
  · intro bad pref
    obtain ⟨m,_,_,v⟩ := universal_small G bad
    apply Classical.byContradiction
    intro u
    exact (v Z F c d 0).mp (h _ ((v Y D a b 0).mpr u)) pref
  · exact fromProbe (h _)

end TLCA12.Offset.SpanTest
